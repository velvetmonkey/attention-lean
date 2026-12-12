#!/usr/bin/env python3
"""Bind split proof outputs to source-build events and this workflow run."""

import argparse
import hashlib
import json
import re
import shutil
from pathlib import Path


BATCHES = ('FF', 'FT', 'TF', 'TT')
EVENT = re.compile(r"\b(Built|Replayed) (AttentionLean(?:\.[A-Za-z0-9_']+)+)(?![:\w.])")


def sources():
    result = {'.'.join(p.with_suffix('').parts) for p in Path('AttentionLean').rglob('*.lean')}
    if not result:
        raise ValueError('No AttentionLean source modules')
    return result


def events(path):
    log = re.sub(r'\x1b\[[0-9;]*m', '', path.read_text(errors='replace'))
    built, replayed = set(), set()
    for action, module in EVENT.findall(log):
        (built if action == 'Built' else replayed).add(module)
    return built, replayed


def oleans(build):
    root = build / 'lib' / 'lean' / 'AttentionLean'
    result = {}
    for path in root.rglob('*.olean'):
        module = '.'.join(('AttentionLean', *path.relative_to(root).with_suffix('').parts))
        result[module] = path
    return result


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(condition, message):
    if not condition:
        raise ValueError(message)


def create(args):
    built, replayed = events(Path(args.log))
    files = oleans(Path(args.build))
    expected = f'AttentionLean.Parity4AchieveR3{args.batch}'
    check(not replayed, f'Replayed source module in {args.batch}: {sorted(replayed)}')
    check(expected in built, f'{expected} was not Built')
    check(set(files) == built, f'Built/.olean mismatch: missing={sorted(built-set(files))}, extra={sorted(set(files)-built)}')
    check(built <= sources(), 'Unknown source module in batch')
    data = {'batch': args.batch, 'run_id': args.run_id, 'commit_sha': args.commit,
            'modules': {m: {'olean_sha256': digest(p), 'run_id': args.run_id,
                            'commit_sha': args.commit} for m, p in sorted(files.items())}}
    Path(args.output).write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')
    print(f'{args.batch}: {len(files)} source-built modules; no Replayed modules')


def verify_batches(root, run_id, commit):
    manifests = []
    for batch in BATCHES:
        folder = root / batch
        data = json.loads((folder / 'manifest.json').read_text())
        check(data['batch'] == batch, f'Wrong batch in {folder}')
        check(data['run_id'] == run_id and data['commit_sha'] == commit,
              f'Wrong run or commit in {folder}')
        files = oleans(folder / 'build')
        listed = data['modules']
        check(set(files) == set(listed), f'Unlisted or missing .olean in {folder}')
        built, replayed = events(folder / 'proof-build.log')
        check(not replayed, f'Replayed source module in {batch}: {sorted(replayed)}')
        check(built == set(listed), f'Build log and manifest differ in {batch}')
        check(f'AttentionLean.Parity4AchieveR3{batch}' in built,
              f'Missing heavy batch {batch}')
        for module, path in files.items():
            entry = listed[module]
            check(entry['run_id'] == run_id and entry['commit_sha'] == commit,
                  f'Wrong provenance for {module}')
            check(entry['olean_sha256'] == digest(path), f'Hash mismatch for {module}')
        manifests.append(data)
    return manifests


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('mode', choices=('create', 'restore', 'final'))
    parser.add_argument('--batch', choices=BATCHES)
    parser.add_argument('--log')
    parser.add_argument('--build', default='.lake/build')
    parser.add_argument('--artifacts', default='batch-artifacts')
    parser.add_argument('--output')
    parser.add_argument('--run-id', required=True)
    parser.add_argument('--commit', required=True)
    args = parser.parse_args()
    try:
        if args.mode == 'create':
            check(bool(args.batch and args.log and args.output), 'create arguments missing')
            create(args)
            return
        manifests = verify_batches(Path(args.artifacts), args.run_id, args.commit)
        trusted = set().union(*(set(d['modules']) for d in manifests))
        check(trusted <= sources(), f'Unknown source modules: {sorted(trusted-sources())}')
        if args.mode == 'restore':
            target = Path(args.build)
            check(not target.exists(), f'Build path already exists: {target}')
            for batch in BATCHES:
                shutil.copytree(Path(args.artifacts) / batch / 'build', target,
                                dirs_exist_ok=True)
            # Every consumed source .olean must still match a same-run manifest.
            final_files = oleans(target)
            check(set(final_files) == trusted, 'Restored module set differs from manifests')
            for module, path in final_files.items():
                hashes = {d['modules'][module]['olean_sha256'] for d in manifests
                          if module in d['modules']}
                check(digest(path) in hashes, f'Restored hash mismatch for {module}')
            print(f'Restored {len(final_files)} authenticated source modules')
            return
        check(bool(args.log), 'final log missing')
        built, replayed = events(Path(args.log))
        check(replayed <= trusted, f'Untrusted Replayed modules: {sorted(replayed-trusted)}')
        all_built = trusted | built
        check(all_built == sources(),
              f'Module coverage mismatch: missing={sorted(sources()-all_built)}, extra={sorted(all_built-sources())}')
        files = oleans(Path(args.build))
        check(set(files) == sources(), 'Final .olean set does not equal source set')
        if args.output:
            Path(args.output).write_text(json.dumps(sorted(trusted)) + '\n')
        print(f'All {len(sources())} modules Built from source in this run; '
              f'{len(replayed)} authenticated same-run modules Replayed by final Lake job')
    except (ValueError, KeyError, OSError) as exc:
        parser.exit(1, f'PROVENANCE FAILURE: {exc}\n')


if __name__ == '__main__':
    main()
