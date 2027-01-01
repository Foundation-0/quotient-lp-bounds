#!/bin/bash
# Optional local replay of all design wins and the two largest decreases.
set -euo pipefail
cd "$(dirname "$0")/.."
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
root=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -r designs higher "$work/"
mkdir -p "$work/search/out"
cp search/*.py search/contact.c search/compile.sh "$work/search/"
ln -s "$root/prior_art" "$work/prior_art"
cd "$work"
python -I -B designs/triangle.py
python -I -B designs/hadamard.py
python -I -B higher/affine_plane.py
diff -qr designs/wins "$root/designs/wins"
echo "All eight design starts reproduced"
bash search/compile.sh
echo '32-179' > single.key
python -B search/refine.py 1300 1.45e-12 5 single.key
python -B search/advance.py single.key
python -B search/dense.py
python -B search/descend.py
for file in search/out/32-{178,179}.csv search/from179/32-177.csv; do
  cmp "$file" "$root/$file"
  echo "Reproduced $file"
done
