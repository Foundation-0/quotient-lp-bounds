#!/bin/bash
set -eu -o pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
out=${1:-$(mktemp -d)}
mkdir -p "$out"
verifier=verify_spherical_codes.py
echo "Receipts in $out"
sha256sum --check --quiet DATA_SHA256SUMS
(cd codes && sha256sum --check --quiet SHA256SUMS)
{
  date -u '+Started %FT%TZ'
  python3 --version
  echo 'CUDA_VISIBLE_DEVICES=""'
  sha256sum "$verifier" DATA_SHA256SUMS codes/SHA256SUMS comparisons.csv
} > "$out/R4.txt"
run_mode() {
  local label="$1"
  shift
  echo "python3 $* $verifier"
  python3 "$@" "$verifier" > "$out/$label.txt"
  echo "exit 0    python3 $* $verifier    $(date -u +%FT%TZ)" >> "$out/R4.txt"
}
run_mode isolated -I -B
run_mode optimized -I -O -B
run_mode warnings -I -B -W error
for prefix in ''; do
  cmp "$out/${prefix}isolated.txt" "$out/${prefix}optimized.txt"
  cmp "$out/${prefix}isolated.txt" "$out/${prefix}warnings.txt"
done
{
  (cd "$out" && sha256sum {isolated,optimized,warnings}.txt)
  echo "Rejected mutations $(grep -c '^REJECT ' "$out/isolated.txt")"
  tail -1 "$out/isolated.txt"
  echo "R4 3/3 exit zero, byte-identical outputs across all modes for each program"
} >> "$out/R4.txt"
cat "$out/R4.txt"
