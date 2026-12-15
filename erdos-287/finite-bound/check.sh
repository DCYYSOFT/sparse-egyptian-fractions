#!/bin/sh
set -eu
cd "$(dirname "$0")"
version=$(lean --version)
case "$version" in
  'Lean (version 4.36.0,'*) ;;
  *) echo "Expected Lean 4.36.0, got $version" >&2; exit 1 ;;
esac
printf '%s\n' "$version"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"
grep -F 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842' lakefile.toml
grep -F 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842' lake-manifest.json
shasum -a 256 -c R9-SHA256SUMS
deps=${ERDOS287_MATHLIB_PATH:?"Set ERDOS287_MATHLIB_PATH to the pinned Mathlib dependency path"}
build=$(mktemp -d "${TMPDIR:-/tmp}/erdos287-r72.XXXXXXXX")
printf 'New empty output directory %s\n' "$build"
mkdir -p "$build/Erdos287"
export LEAN_PATH="$build:$deps"
for name in Basic Sequence Finite Rational Coverage SmallLayers Endpoint Harmonic Layers Five Row PrimeCheck Primes FinBridge FiniteR9 Audit ExtensionRow ExtensionEndpoint Extension ExtensionAudit; do
  printf 'Checking %s  ' "$name"
  date -u '+%Y-%m-%d %H:%M:%S UTC'
  lean -j1 -s 131072 -o "$build/Erdos287/$name.olean" "Erdos287/$name.lean"
done
printf 'All 20 modules passed.\n'
