#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
src="$PWD"
work=$(mktemp -d)
echo "Rebuilding in $work"
mkdir -p "$work/codes" "$work/certificates"
cp -r build.py ledgers.py search lifts lp "$work/"
ln -s "$src/prior_art" "$work/prior_art"
cd "$work"
(cd lifts && python3 -I -B build.py > "$work/lift.log")
for name in packs binary splice; do cmp "lifts/$name.json" "$src/lifts/$name.json"; done
python3 -B build.py > "$work/build.log"
cmp comparisons.csv "$src/comparisons.csv"
diff -qr codes "$src/codes"
cmp certificates/targets.csv "$src/certificates/targets.csv"
python3 -I -B lp/kissing.py > "$work/kissing.log"
python3 -I -B lp/squares.py
python3 -I -B lp/additional.py certificates/targets.csv certificates/additional.json --workers 5 > "$work/additional.log"
# Separate the local credit file from the immutable pin directory.
unlink prior_art
mkdir prior_art
for file in "$src"/prior_art/*; do
    if [[ $(basename "$file") != credits.csv ]]; then ln -s "$file" prior_art/; fi
done
python3 -B ledgers.py
cmp lifts/comparisons.csv "$src/lifts/comparisons.csv"
cmp prior_art/credits.csv "$src/prior_art/credits.csv"
diff -qr certificates "$src/certificates"
echo 'PASS. Rebuilt codes, lifts, duals, measures, energy and ledgers match.'
