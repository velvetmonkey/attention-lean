#!/usr/bin/env bash
set -euo pipefail

test_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
runner="$test_dir/../scripts/maj7nightfix1209-run.sh"
fixture="$(mktemp)"
trap 'rm -f "$fixture"' EXIT

assert_status() {
  local expected=$1 description=$2 actual
  shift 2
  if "$@" >/dev/null 2>&1; then
    actual=0
  else
    actual=$?
  fi
  if [[ $actual -ne $expected ]]; then
    printf '%s: expected exit %s, got %s\n' "$description" "$expected" "$actual" >&2
    exit 1
  fi
}

check_marker() {
  "$runner" --check-proof-marker "$1"
}

printf 's VERIFIED\n' > "$fixture"
assert_status 0 'plain verdict' check_marker "$fixture"

cr_fixture="$test_dir/fixtures/maj7-drat-trim-cr.log"
printf '\rc turning on binary mode checking\n\rs VERIFIED\n' |
  cmp - "$cr_fixture" || { echo 'leading-CR fixture bytes differ' >&2; exit 1; }
assert_status 0 'observed leading-CR verdict' check_marker "$cr_fixture"

printf 's VERIFIED\r\n' > "$fixture"
assert_status 0 'CRLF verdict' check_marker "$fixture"

printf '\rc progress\n\rs VERIFIED\n' > "$fixture"
assert_status 0 'separate progress and verdict lines' check_marker "$fixture"

printf 'c progress            \rs VERIFIED\n' > "$fixture"
assert_status 0 'same-line redraw' check_marker "$fixture"

printf '\r\rs VERIFIED\n' > "$fixture"
assert_status 0 'repeated leading CR' check_marker "$fixture"

printf 's NOT VERIFIED\n' > "$fixture"
assert_status 1 'invalid plain verdict' check_marker "$fixture"

printf '\rs NOT VERIFIED\n' > "$fixture"
assert_status 1 'invalid leading-CR verdict' check_marker "$fixture"

printf 'c progress            \rs NOT VERIFIED\n' > "$fixture"
assert_status 1 'invalid same-line redraw' check_marker "$fixture"

printf '\r\rs NOT VERIFIED\n' > "$fixture"
assert_status 1 'invalid repeated-CR redraw' check_marker "$fixture"

printf 'prefix s VERIFIED\n' > "$fixture"
assert_status 1 'unanchored marker' check_marker "$fixture"

printf '\rs VERIFIED but invalid\n' > "$fixture"
assert_status 1 'partial marker' check_marker "$fixture"

printf 's VERIFIED\rBAD\n' > "$fixture"
assert_status 1 'nonfinal verified redraw' check_marker "$fixture"

: > "$fixture"
assert_status 1 'empty file' check_marker "$fixture"
assert_status 2 'missing file' check_marker "$fixture.missing"
assert_status 2 'missing filename' "$runner" --check-proof-marker
assert_status 2 'extra argument' "$runner" --check-proof-marker "$fixture" extra

echo 'proof marker parser passed'
