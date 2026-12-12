#!/usr/bin/env bash
set -euo pipefail

runner="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)/scripts/maj7nightfix1209-run.sh"
fixture="$(mktemp)"
trap 'rm -f "$fixture"' EXIT

printf 's VERIFIED\n' > "$fixture"
bash "$runner" --check-proof-marker "$fixture"

crlf_fixture="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/fixtures/maj7-drat-trim-crlf.log"
bash "$runner" --check-proof-marker "$crlf_fixture"

printf '\rs VERIFIED\n' > "$fixture"
bash "$runner" --check-proof-marker "$fixture"

printf '\rc progress\n\rs VERIFIED\n' > "$fixture"
bash "$runner" --check-proof-marker "$fixture"

printf 'prefix s VERIFIED\n' > "$fixture"
if bash "$runner" --check-proof-marker "$fixture"; then
  echo 'accepted an unanchored marker' >&2
  exit 1
fi

printf '\rs VERIFIED but invalid\n' > "$fixture"
if bash "$runner" --check-proof-marker "$fixture"; then
  echo 'accepted a partial marker' >&2
  exit 1
fi

echo 'proof marker parser passed'
