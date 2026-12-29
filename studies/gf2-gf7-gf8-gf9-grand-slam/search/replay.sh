#!/bin/sh
# Run with the discovery environment activated. Work files stay outside the study.
set -eu
cd "$(dirname "$0")/.."
work=$(mktemp -d)
printf 'Work directory %s\n' "$work"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
case "${1:-frontier}" in
  frontier)
    for q in 2 7 8 9; do
        python3 -B search/frontier.py lift "$q" "$work"
    done
    ;;
  discover)
    for t in advance precise tableau; do
        g++ -O3 -o "$work/$t" "search/$t.cpp" -lquadmath -lgmpxx -lgmp
    done
    discover_field() {
        for program in lp complete layers split; do
            python3 -B "search/$program.py" "$1" "$work" > "$work/$program$1.log"
        done
        if [ "$1" != 2 ]; then
            python3 -B search/residues.py "$1" "$work" > "$work/residues$1.log"
        fi
    }
    discover_field 2 & binary=$!
    discover_field 9 & nonary=$!
    discover_field 8 & octary=$!
    discover_field 7
    wait "$binary"
    wait "$nonary"
    wait "$octary"
    python3 -B search/splitdual.py "$work"
    python3 -B search/assemble.py "$work" "$work/results" > "$work/results.log"
    cmp certificates/coverage.csv "$work/results/coverage.csv"
    cmp certificates/claims.csv "$work/results/claims.csv"
    ;;
  *) echo 'Pass frontier or discover' >&2; exit 2;;
esac
python3 -I -B -W error audit/sweep.py "$work" > "$work/audit.txt"
cat "$work/audit.txt"
cmp verification/sweep.txt "$work/audit.txt"
