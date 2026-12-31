#!/usr/bin/env bash
# Run both independent checkers, compare raw stdout, and retain one exact copy.
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
verifier=verify_cohn_elkies_exact.py
run_mode() {
    local name="$1"
    shift
    python3 "$@" "$verifier" > "$work/$name.out"
    python3 "$@" check_theta.py > "$work/$name.theta"
    printf '%s  ' "$*"
    sha256sum "$work/$name.out" | cut -d' ' -f1
}
{
    python3 --version
    run_mode plain -I -B
    run_mode optimized -I -O -B
    run_mode warnings -I -B -W error
    for ext in out theta; do
        cmp "$work/plain.$ext" "$work/optimized.$ext"
        cmp "$work/plain.$ext" "$work/warnings.$ext"
    done
    echo "PASS 3/3 byte-identical verifier outputs (SHA-256 above)"
    echo "PASS 3/3 byte-identical theta audits"
    cat "$work/plain.theta"
} | tee "$work/parity"
cp "$work/plain.out" R4.txt
cp "$work/parity" R4-parity.txt
