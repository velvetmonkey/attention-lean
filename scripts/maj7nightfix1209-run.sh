#!/usr/bin/env bash
# Audit copy of the 2026-12-09 night run. The full run below uses its frozen
# inputs, host paths, and Python environment; only --check-proof-marker is
# portable and used by CI.
set -u

proof_marker_verified() {
  # A redraw may leave earlier text or multiple CRs on the physical line.
  # Require the final redraw segment to be exactly the verified verdict.
  grep -qE $'(^|\r)s VERIFIED\r?$' "$1"
}

if [[ ${1:-} == --check-proof-marker ]]; then
  [[ $# -eq 2 ]] || exit 2
  proof_marker_verified "$2"
  exit $?
fi

cd /home/monkey/scratch/maj7night1209 || exit 1
base=/home/monkey/reports/maj7nightfix1209
py=/home/monkey/scratch/maj7sat1208/.venv/bin/python
script=scripts/maj7_witness_sat_sb.py
cnf=${base}.cnf
kissat=.solver-tools/kissat/build/kissat
trim=.solver-tools/drat-trim/drat-trim

printf '%s\n' "$(date -u +%Y-%m-%dT%H:%M:%SZ)" > "${base}.start-utc"
if [[ $(sha256sum "$script" | cut -d' ' -f1) != e15c9e80ec99af6906ed2d52c3ae3813215ba8a768102542ee925b367551b8fa ||
      $(sha256sum "$cnf" | cut -d' ' -f1) != 48363701e52db30b75c51af6a7937182c6b6c5b39cf7b2a5b5d601a95949765d ]]; then
  printf '%s\n' 'Frozen script or CNF hash mismatch; no solver started' > "${base}.blocker"
  exit 1
fi

run_cadical() {
  timeout --signal=TERM --kill-after=30s 42000s taskset -c 0 "$py" "$script" \
    --mode maj7 --limit-seconds 42000 --proof "${base}-cadical.drat" \
    --result "${base}-cadical.json" > "${base}-cadical.log" 2>&1
  rc=$?
  printf '%s\n' "$rc" > "${base}-cadical.exit"
  if [[ $rc -eq 0 ]] && grep -q '^VERDICT SAT$' "${base}-cadical.log" &&
     grep -q '^independent checker PASS:' "${base}-cadical.log"; then
    printf '%s\n' 'SAT independently checked' > "${base}-cadical.verification"
  elif [[ $rc -eq 0 ]] && grep -q '^VERDICT UNSAT$' "${base}-cadical.log" &&
       [[ -s "${base}-cadical.drat" ]]; then
    "$trim" "$cnf" "${base}-cadical.drat" > "${base}-cadical-proofcheck.log" 2>&1
    verify_rc=$?
    printf '%s\n' "$verify_rc" > "${base}-cadical-proofcheck.exit"
    if [[ $verify_rc -eq 0 ]] && proof_marker_verified "${base}-cadical-proofcheck.log"; then
      printf '%s\n' 'UNSAT certificate verified' > "${base}-cadical.verification"
    else
      printf '%s\n' 'UNSAT certificate verification failed' > "${base}-cadical.verification"
    fi
  else
    printf '%s\n' 'No verified result' > "${base}-cadical.verification"
  fi
}

run_kissat() {
  timeout --signal=TERM --kill-after=30s 42000s taskset -c 1 "$kissat" \
    --time=42000 "$cnf" "${base}-kissat.drat" > "${base}-kissat.log" 2>&1
  rc=$?
  printf '%s\n' "$rc" > "${base}-kissat.exit"
  if [[ $rc -eq 10 ]] && grep -q '^s SATISFIABLE' "${base}-kissat.log"; then
    "$py" "$script" --mode check-model --kissat-log "${base}-kissat.log" \
      --result "${base}-kissat-checked.json" > "${base}-kissat-modelcheck.log" 2>&1
    verify_rc=$?
    printf '%s\n' "$verify_rc" > "${base}-kissat-modelcheck.exit"
    if [[ $verify_rc -eq 0 ]]; then
      printf '%s\n' 'SAT independently checked' > "${base}-kissat.verification"
    else
      printf '%s\n' 'SAT model verification failed' > "${base}-kissat.verification"
    fi
  elif [[ $rc -eq 20 ]] && grep -q '^s UNSATISFIABLE' "${base}-kissat.log" &&
       [[ -s "${base}-kissat.drat" ]]; then
    "$trim" "$cnf" "${base}-kissat.drat" > "${base}-kissat-proofcheck.log" 2>&1
    verify_rc=$?
    printf '%s\n' "$verify_rc" > "${base}-kissat-proofcheck.exit"
    if [[ $verify_rc -eq 0 ]] && proof_marker_verified "${base}-kissat-proofcheck.log"; then
      printf '%s\n' 'UNSAT certificate verified' > "${base}-kissat.verification"
    else
      printf '%s\n' 'UNSAT certificate verification failed' > "${base}-kissat.verification"
    fi
  else
    printf '%s\n' 'No verified result' > "${base}-kissat.verification"
  fi
}

run_cadical &
cadical_pid=$!
run_kissat &
kissat_pid=$!
wait "$cadical_pid"
wait "$kissat_pid"
