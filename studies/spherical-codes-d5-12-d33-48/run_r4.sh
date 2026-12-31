#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
out="${1:-$(mktemp -d)}"
mkdir -p "$out"
date -u '+%FT%TZ' > "$out/start.txt"
run_mode() {
    local name="$1"
    shift
    python3 "$@" verify_spherical.py "${expect[@]}" > "$out/$name.txt"
    python3 "$@" prior_art/literature/screen.py > "$out/screen-$name.txt"
    python3 "$@" prior_art/literature/supplement.py > "$out/supplement-$name.txt"
    printf 'exit 0  python3 %s  ' "$*" > "$out/$name.status"
    date -u '+%FT%TZ' >> "$out/$name.status"
}
expect=()
if test -e R4.txt; then expect=(--expect); fi
run_mode isolated -I -B & a=$!
run_mode optimized -I -O -B & b=$!
run_mode warnings -I -B -W error & c=$!
wait "$a"
wait "$b"
wait "$c"
for prefix in '' screen- supplement-; do
    cmp "$out/${prefix}isolated.txt" "$out/${prefix}optimized.txt"
    cmp "$out/${prefix}isolated.txt" "$out/${prefix}warnings.txt"
done
cmp "$out/screen-isolated.txt" prior_art/literature/screen.txt
cmp "$out/supplement-isolated.txt" prior_art/literature/supplement.txt
if ! test -e R4.txt; then cp "$out/isolated.txt" R4.txt; fi
{
    python3 --version
    printf 'CUDA_VISIBLE_DEVICES=""\nStarted '
    cat "$out/start.txt"
    cat "$out"/{isolated,optimized,warnings}.status
    sha256sum verify_spherical.py R4.txt
    (cd "$out" && sha256sum {,screen-,supplement-}{isolated,optimized,warnings}.txt)
    echo 'R4 PASS. Byte-identical stdout in all three modes for each program.'
} | tee "$out/parity.txt"
