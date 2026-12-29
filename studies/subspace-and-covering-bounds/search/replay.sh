#!/usr/bin/env bash
# Offline replay. --record writes the verified table and one byte-identical transcript.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")/.."
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
if [[ ${1:-} == --record ]]; then
    python3 -I -B verify_subspace_covering_exact.py --csv > "$build/results.csv"
    cp "$build/results.csv" results.csv
fi
python3 -I -B verify_subspace_covering_exact.py > "$build/plain"
python3 -I -O -B verify_subspace_covering_exact.py > "$build/optimized"
python3 -I -B -W error verify_subspace_covering_exact.py > "$build/warnings"
cmp "$build/plain" "$build/optimized"
cmp "$build/plain" "$build/warnings"
(cd "$build" && sha256sum plain optimized warnings) > "$build/modes"
if [[ ${1:-} == --record ]]; then
    cp "$build/plain" R4.txt
    cp "$build/modes" R4_modes.sha256
fi
cmp R4.txt "$build/plain"
cmp R4_modes.sha256 "$build/modes"
cat "$build/modes"
tail -12 R4.txt
