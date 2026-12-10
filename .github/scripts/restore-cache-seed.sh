#!/usr/bin/env bash
set -euo pipefail

seed_dir=$(mktemp -d)
trap 'rm -rf "$seed_dir"' EXIT
seed_url="https://github.com/${GITHUB_REPOSITORY}/releases/download/ci-cache-seed-v4.36.0"
for asset in lake-build-seed.tar.zst SHA256SUMS PROVENANCE.md; do
  curl -fsSL --retry 2 -o "$seed_dir/$asset" "$seed_url/$asset"
done

(cd "$seed_dir" && sha256sum -c SHA256SUMS)
expected_source="${CI_SOURCE_SHA}"
expected_toolchain=$(cat lean-toolchain)
expected_manifest=$(sha256sum lake-manifest.json | cut -d ' ' -f 1)
grep -Fxq "Source-SHA: $expected_source" "$seed_dir/PROVENANCE.md"
grep -Fxq "Lean-Toolchain: $expected_toolchain" "$seed_dir/PROVENANCE.md"
grep -Fxq "Lake-Manifest-SHA256: $expected_manifest" "$seed_dir/PROVENANCE.md"

# Extract completely before overlaying the restored (possibly partial) cache.
if tar --zstd -tf "$seed_dir/lake-build-seed.tar.zst" | grep -Ev '^(\.lake/|\.lake/build(/.*)?)$'; then
  echo "Seed contains paths outside .lake/build" >&2
  exit 1
fi
mkdir -p "$seed_dir/unpacked"
tar --zstd -xf "$seed_dir/lake-build-seed.tar.zst" -C "$seed_dir/unpacked"
test -d "$seed_dir/unpacked/.lake/build"
mkdir -p .lake/build
cp -a "$seed_dir/unpacked/.lake/build/." .lake/build/
echo "Verified source-matched CI build seed restored"
