#!/usr/bin/env python3
"""Exact SAT model for k-witness strict majority; no symmetry assumptions.

Each witness uses n ordered, distinct-variable decision-list rules.  In an
arbitrary DL, after the first test of variable i with bit b has failed, a
later test of (i,b) is unreachable and a later test of (i,!b) always fires.
Deleting the former or replacing the latter's tail by its output removes a
repeat without changing the function.  Thus at most n distinct-variable
rules suffice.  A shorter list pads its unused rules with the default output.
`fixable_iff_dl` proves the resulting class equals Fixable.
The arbitrary aggregator exists exactly when every opposite-target pair has
different witness signatures.  No witness, variable, sign, or output symmetry
breaking is used.  For maj7/5 only, two entailed constraints reuse the
in-kernel kill ladder: `maj7_five_witness_sign_purity` gives a common first
literal sign, and `maj7_no_shared_face_pair` gives distinct first variables.
"""

import argparse
import json
import shutil
import time
from itertools import product
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver, pysolvers


def majority(x, n):
    return x.bit_count() > n // 2


def direct_fixable(table, n):
    """Literal transcription of ParityN.Fixable on all 3^n restrictions."""
    for rho in product((-1, 0, 1), repeat=n):
        cube = [x for x in range(1 << n)
                if all(r == -1 or ((x >> i) & 1) == r
                       for i, r in enumerate(rho))]
        if not any(len({(table >> x) & 1 for x in cube
                        if ((x >> i) & 1) == b}) == 1
                   for i in range(n) for b in (0, 1)
                   if rho[i] != 1 - b):
            return False
    return True


def check(witnesses, n):
    if len(witnesses) == 0:
        return False, "empty witness tuple"
    for i, table in enumerate(witnesses):
        if not direct_fixable(table, n):
            return False, f"witness {i} is not Fixable"
    fibers = {}
    for x in range(1 << n):
        sig = sum(((w >> x) & 1) << i for i, w in enumerate(witnesses))
        value = int(majority(x, n))
        if sig in fibers and fibers[sig][0] != value:
            return False, (f"separation fails at signature {sig}, "
                           f"opposite pair ({fibers[sig][1]}, {x})")
        fibers[sig] = (value, x)
    aggregator = [fibers.get(sig, (0, None))[0]
                  for sig in range(1 << len(witnesses))]
    if any(aggregator[sum(((w >> x) & 1) << i
                          for i, w in enumerate(witnesses))] != majority(x, n)
           for x in range(1 << n)):
        return False, "aggregator check failed"
    return True, aggregator


def add_equiv(cnf, a, b):
    cnf.append([-a, b])
    cnf.append([a, -b])


def add_ite(cnf, out, cond, yes, no):
    # yes and no can be literals; out = (cond ? yes : no).
    cnf.extend([[-cond, -yes, out], [-cond, yes, -out],
                [cond, -no, out], [cond, no, -out]])


def build(n, k, strong_purity=False, essential=False, separation=True):
    pool, cnf = IDPool(), CNF()
    V = lambda *key: pool.id(key)
    # Every rule selects one unused variable; thus the n rules form a
    # permutation.  b and c are its tested bit and returned bit.
    for w in range(k):
        for s in range(n):
            lits = [V('sel', w, s, i) for i in range(n)]
            cnf.extend(CardEnc.equals(lits, 1, vpool=pool,
                                      encoding=EncType.pairwise).clauses)
        for i in range(n):
            cnf.extend(CardEnc.equals([V('sel', w, s, i) for s in range(n)],
                                      1, vpool=pool,
                                      encoding=EncType.pairwise).clauses)
        for x in range(1 << n):
            add_equiv(cnf, V('out', w, x), V('val', w, 0, x))
            add_equiv(cnf, V('val', w, n, x), V('default', w))
            for s in range(n):
                match = V('match', w, s, x)
                bit, ret = V('bit', w, s), V('ret', w, s)
                for i in range(n):
                    sel = V('sel', w, s, i)
                    # sel -> match == (bit == x_i).
                    expected = bit if ((x >> i) & 1) else -bit
                    cnf.extend([[-sel, -match, expected],
                                [-sel, match, -expected]])
                add_ite(cnf, V('val', w, s, x), match, ret,
                        V('val', w, s + 1, x))
    if (n, k) == (7, 5):
        # Every first rule makes its literal's halfcube constant. These are
        # necessary consequences of the named Lean theorems, not WLOG choices.
        for w in range(1, k):
            add_equiv(cnf, V('bit', w, 0), V('bit', 0, 0))
        for i in range(n):
            for w in range(k):
                for v in range(w + 1, k):
                    cnf.append([-V('sel', w, 0, i), -V('sel', v, 0, i)])
        if strong_purity:
            # A face constancy flag is equivalent to all 64 outputs on that
            # face being 0 or 1. Sign purity excludes opposite-sign flags;
            # no-shared-face excludes flags for distinct witnesses together.
            sign = V('bit', 0, 0)
            for w in range(k):
                for i in range(n):
                    for b in (0, 1):
                        face = [x for x in range(1 << n)
                                if ((x >> i) & 1) == b]
                        zero, one = V('face0', w, i, b), V('face1', w, i, b)
                        for x in face:
                            out = V('out', w, x)
                            cnf.append([-zero, -out])
                            cnf.append([-one, out])
                        cnf.append([zero] + [V('out', w, x) for x in face])
                        cnf.append([one] + [-V('out', w, x) for x in face])
                        if b == 0:
                            cnf.extend([[-sign, -zero], [-sign, -one]])
                        else:
                            cnf.extend([[sign, -zero], [sign, -one]])
                        for v in range(w):
                            for c in (0, 1):
                                cnf.append([-V(f'face{c}', v, i, b), -zero])
                                cnf.append([-V(f'face{c}', v, i, b), -one])
    positives = [x for x in range(1 << n) if majority(x, n)]
    negatives = [x for x in range(1 << n) if not majority(x, n)]
    for x in (positives if separation or essential else ()):
        for y in negatives:
            diffs = []
            for w in range(k):
                a, b, d = V('out', w, x), V('out', w, y), V('diff', w, x, y)
                cnf.extend([[-a, -b, -d], [a, b, -d],
                            [a, -b, d], [-a, b, d]])
                diffs.append(d)
            if separation:
                cnf.append(diffs)
    if essential:
        if (n, k) != (7, 5):
            raise ValueError('essential witness clauses are proved only for maj7/5')
        # If witness w had no uniquely separated opposite-target pair,
        # deleting w would leave a four-witness solution, contradicting
        # `maj7_no_four_fixable_witnesses`.
        for w in range(k):
            unique = []
            for x in positives:
                for y in negatives:
                    u = V('unique', w, x, y)
                    unique.append(u)
                    cnf.append([-u, V('diff', w, x, y)])
                    for v in range(k):
                        if v != w:
                            cnf.append([-u, -V('diff', v, x, y)])
            cnf.append(unique)
    return cnf, pool


def solve(n, k, solver_name='cadical195', proof=None, limit_seconds=None,
          strong_purity=False, essential=False):
    start = time.monotonic()
    cnf, pool = build(n, k, strong_purity=strong_purity,
                      essential=essential)
    print(f"CNF n={n} k={k} strong_purity={strong_purity} "
          f"essential={essential}: "
          f"{pool.top} variables, {len(cnf.clauses)} clauses; "
          f"encode {time.monotonic()-start:.1f}s", flush=True)
    with Solver(name=solver_name, bootstrap_with=cnf.clauses,
                with_proof=proof is not None) as solver:
        if limit_seconds is None:
            sat = solver.solve()
        else:
            while True:
                solver.conf_budget(1_000_000)
                sat = solver.solve_limited()
                if sat is not None:
                    break
                elapsed = time.monotonic() - start
                print(f"progress n={n} k={k}: {elapsed:.1f}s "
                      f"{solver.accum_stats()}", flush=True)
                if elapsed >= limit_seconds:
                    print(f"TIMEOUT n={n} k={k}: {elapsed:.1f}s", flush=True)
                    return None, solver.accum_stats()
        stats = solver.accum_stats()
        print(f"solve n={n} k={k}: {'SAT' if sat else 'UNSAT'} "
              f"{time.monotonic()-start:.1f}s {stats}", flush=True)
        if not sat:
            if proof is not None:
                # PySAT's get_proof() loads the entire certificate into RAM.
                # Stream CaDiCaL's binary DRAT file instead.
                backend = solver.solver
                pysolvers.flushpr(backend.prfp)
                backend.prfile.seek(0)
                with open(proof, 'wb') as out:
                    shutil.copyfileobj(backend.prfile, out)
                print(f"proof {proof}: {Path(proof).stat().st_size} bytes",
                      flush=True)
            return False, stats
        model = set(p for p in solver.get_model() if p > 0)
    witnesses = [sum((int(pool.id(('out', w, x)) in model) << x)
                     for x in range(1 << n)) for w in range(k)]
    valid, result = check(witnesses, n)
    if not valid:
        raise AssertionError(f"independent checker rejects SAT model: {result}")
    print(f"independent checker PASS: all {3**n} subcubes per witness, "
          f"all {1<<n} aggregator points", flush=True)
    return {'witnesses': [hex(v) for v in witnesses],
            'aggregator': result, 'stats': stats}, stats


def controls():
    from maj7_witness_search import gen_fixable
    counts = [len(layer) for layer in gen_fixable(4)]
    assert counts == [2, 4, 14, 96, 1050], counts
    for n in range(1, 5):
        # Enumerate all truth tables independently from the subcube definition.
        direct = {f for f in range(1 << (1 << n)) if direct_fixable(f, n)}
        assert len(direct) == counts[n], (n, len(direct), counts[n])
        cnf, pool = build(n, 1, separation=False)
        outputs = [pool.id(('out', 0, x)) for x in range(1 << n)]
        projected = set()
        with Solver(name='cadical195', bootstrap_with=cnf.clauses) as solver:
            while solver.solve():
                model = set(solver.get_model())
                table = sum((int(v in model) << x) for x, v in enumerate(outputs))
                assert table not in projected, (n, table)
                projected.add(table)
                solver.add_clause([-v if v in model else v for v in outputs])
        assert projected == direct, (n, len(projected), len(direct),
                                     projected - direct, direct - projected)
        print(f"projected Fixable n={n} PASS: {len(projected)} tables", flush=True)
    print(f"Fixable counts PASS {counts}", flush=True)
    # First planted tuple: parity on three coordinates is not Fixable.
    parity = sum((((x & 7).bit_count() & 1) << x) for x in range(128))
    ok, reason = check([parity] + [0] * 4, 7)
    assert not ok and 'not Fixable' in reason
    print(f"planted non-Fixable rejection PASS: {reason}", flush=True)
    # Pin a maj7/6 SAT model to the six explicit Lean witnesses. Flip one
    # output of the first dictator. The new witness is still Fixable, and
    # this creates exactly one opposite-majority collision.
    def lean_witness(j, x):
        b = lambda i: (x >> i) & 1
        return int((b(0), b(1),
                    not b(6) or (not b(2) and not b(3) and not b(4)),
                    b(5) and (b(2) or b(3) or b(4) or b(6)),
                    b(4) and (b(2) or b(3)),
                    b(3) and (b(2) or (b(4) and b(5) and b(6))))[j])

    cnf, pool = build(7, 6)
    assumptions = [pool.id(('out', w, x)) *
                   (1 if lean_witness(w, x) else -1)
                   for w in range(6) for x in range(128)]
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as solver:
        assert solver.solve(assumptions=assumptions)
        model = set(solver.get_model())
    witnesses = [sum((int(pool.id(('out', w, x)) in model) << x)
                     for x in range(128)) for w in range(6)]
    assert check(witnesses, 7)[0]
    witnesses[0] ^= 1 << 14
    assert direct_fixable(witnesses[0], 7)
    signatures = [sum(((v >> x) & 1) << w
                      for w, v in enumerate(witnesses)) for x in range(128)]
    collisions = [(x, y) for x in range(128) for y in range(x + 1, 128)
                  if majority(x, 7) != majority(y, 7)
                  and signatures[x] == signatures[y]]
    assert collisions == [(14, 15)], collisions
    ok, reason = check(witnesses, 7)
    assert not ok and 'opposite pair (14, 15)' in reason, reason
    print(f"planted collision rejection PASS: {reason}", flush=True)
    for n, k, expected in ((7, 6, True), (5, 4, True), (5, 3, False)):
        result, _ = solve(n, k)
        assert bool(result) == expected, (n, k, result)
        print(f"control maj{n}/{k} PASS", flush=True)


def strong_control():
    """Exercise the maj7/5-only clauses on positive and negative tuples.

    Separation is omitted because maj7/5 is the open problem. Each witness
    computes x_i OR (x_5 AND x_6), for i=0..4. It has a distinct positive
    constant face and a pair separated by that witness alone.
    """
    cnf, pool = build(7, 5, strong_purity=True, essential=True,
                      separation=False)
    V = lambda *key: pool.id(key)
    assumptions = []
    for w in range(5):
        order = [w, 5, 6] + [i for i in range(7) if i not in (w, 5, 6)]
        for s, i in enumerate(order):
            assumptions.append(V('sel', w, s, i))
            assumptions.append(V('bit', w, s) * (1 if s != 1 else -1))
            assumptions.append(V('ret', w, s) * (1 if s in (0, 2) else -1))
        assumptions.append(-V('default', w))
        for x in range(128):
            value = ((x >> w) & 1) or (((x >> 5) & 1) and ((x >> 6) & 1))
            assumptions.append(V('out', w, x) * (1 if value else -1))
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as solver:
        assert solver.solve(assumptions=assumptions), 'positive maj7/5 tuple rejected'
    print('strong and essential maj7/5 positive control PASS', flush=True)

    def table(f):
        return sum(int(f(x)) << x for x in range(128))

    positive = [table(lambda x, i=i: ((x >> i) & 1) or
                      (((x >> 5) & 1) and ((x >> 6) & 1)))
                for i in range(5)]
    mixed = positive.copy()
    mixed[1] = table(lambda x: (x >> 1) & 1)  # two opposite-sign faces
    shared = positive.copy()
    shared[1] = table(lambda x: ((x >> 1) & 1) or ((x >> 0) & 1))
    duplicate = positive.copy()
    duplicate[3] = duplicate[4] = table(
        lambda x: ((x >> 3) & 1) or ((x >> 4) & 1))

    def sat_with_outputs(tables, strong=False, essential=False):
        formula, ids = build(7, 5, strong_purity=strong,
                             essential=essential, separation=False)
        pins = [ids.id(('out', w, x)) *
                (1 if (tables[w] >> x) & 1 else -1)
                for w in range(5) for x in range(128)]
        with Solver(name='cadical195', bootstrap_with=formula.clauses) as solver:
            return solver.solve(assumptions=pins)

    for label, tables, strong, essential in (
            ('sign purity', mixed, True, False),
            ('no shared face', shared, True, False),
            ('essential witnesses', duplicate, False, True)):
        assert sat_with_outputs(tables), f'{label}: base rejected control tuple'
        assert not sat_with_outputs(tables, strong, essential), (
            f'{label}: missing constraint accepted control tuple')
        print(f'{label} negative control PASS', flush=True)


def check_kissat_model(logfile, strong_purity=False, essential=False):
    lines = Path(logfile).read_text().splitlines()
    if not any(line.startswith('s SATISFIABLE') for line in lines):
        raise ValueError('Kissat log does not report SAT')
    model = {int(word) for line in lines if line.startswith('v ')
             for word in line.split()[1:] if int(word) > 0}
    if not model:
        raise ValueError('Kissat log has no model')
    _, pool = build(7, 5, strong_purity=strong_purity,
                    essential=essential)
    witnesses = [sum((int(pool.id(('out', w, x)) in model) << x)
                     for x in range(128)) for w in range(5)]
    valid, aggregator = check(witnesses, 7)
    if not valid:
        raise AssertionError(f'Kissat model rejected: {aggregator}')
    return {'witnesses': [hex(v) for v in witnesses],
            'aggregator': aggregator}


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--mode', choices=('controls', 'strong-control', 'maj7',
                                      'maj5-control', 'check-model'),
                   required=True)
    p.add_argument('--proof')
    p.add_argument('--result')
    p.add_argument('--cnf', help='write the exact DIMACS formula for DRAT checking')
    p.add_argument('--limit-seconds', type=int, default=21600)
    p.add_argument('--kissat-log')
    p.add_argument('--strong-purity', action='store_true')
    p.add_argument('--essential', action='store_true')
    args = p.parse_args()
    if args.mode == 'controls':
        controls()
        strong_control()
    elif args.mode == 'strong-control':
        strong_control()
    elif args.mode == 'maj5-control':
        if not args.cnf:
            p.error('--mode maj5-control requires --cnf')
        cnf, _ = build(5, 3)
        cnf.to_file(args.cnf)
        print(f'maj5/3 CNF: {len(cnf.clauses)} clauses at {args.cnf}', flush=True)
    elif args.mode == 'check-model':
        if not args.kissat_log:
            p.error('--check-model requires --kissat-log')
        result = check_kissat_model(args.kissat_log,
                                    strong_purity=args.strong_purity,
                                    essential=args.essential)
        if args.result:
            Path(args.result).write_text(json.dumps(result, indent=2) + '\n')
        print(json.dumps(result), flush=True)
    else:
        if args.cnf:
            cnf, _ = build(7, 5, strong_purity=args.strong_purity,
                           essential=args.essential)
            cnf.to_file(args.cnf)
        result, stats = solve(7, 5, proof=args.proof,
                              limit_seconds=args.limit_seconds,
                              strong_purity=args.strong_purity,
                              essential=args.essential)
        if args.result:
            Path(args.result).write_text(json.dumps(
                result if result is not None else
                {'verdict': 'TIMEOUT', 'stats': stats}, indent=2) + '\n')
        print(f"VERDICT {'TIMEOUT' if result is None else 'SAT' if result else 'UNSAT'}",
              flush=True)


if __name__ == '__main__':
    main()
