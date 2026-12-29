#!/usr/bin/env bash
# Independent temporary rebuild of all C witnesses, source tables and subspace certificates.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export RAYON_NUM_THREADS=1 UV_CONCURRENT_DOWNLOADS=1 UV_CONCURRENT_BUILDS=1 UV_CONCURRENT_INSTALLS=1
cd "$(dirname "$0")/.."
src=$PWD
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir "$build/witnesses" "$build/certificates" "$build/prior_art"
# Third-party source documents are not staged (copyright); the public URLs
# are cited in prior_art/README.md. When they are downloaded into
# prior_art/, the comparison tables are regenerated and checked too.
if compgen -G "prior_art/*.pdf" > /dev/null; then
    cp prior_art/*.pdf "$build/prior_art/"
    for f in prior_art/*.html; do cp "$f" "$build/prior_art/"; done
fi
for stem in subspace cover cover_algebra; do
    gcc -std=c11 -O3 -Wall -Wextra -Wpedantic -Werror "search/$stem.c" -o "$build/$stem"
done
(
    cd "$build"
    ./subspace
    while read -r q n r dim centers; do
        ./cover "$q" "$n" "$r" "$dim" "$centers" 1 100000 10 0 >"witnesses/cover_${q}_${n}_${r}.json"
    done <<'CASES'
2 7 1 0 16
2 9 1 0 62
2 10 1 0 120
2 10 2 0 30
2 11 2 0 44
2 11 3 0 16
2 12 2 0 78
2 12 4 0 12
2 13 3 1 21
2 14 2 2 62
3 4 1 0 9
3 6 1 0 73
3 6 2 0 17
3 7 1 1 62
3 7 2 0 34
3 8 1 4 6
CASES
    ./cover_algebra
    if compgen -G "$build/prior_art/*.pdf" > /dev/null; then
        python3 -I -B "$src/search/benchmarks.py"
    fi
    python3 -I -B "$src/search/upper.py" > "$build/upper.log"
    if [[ ${1:-} == --with-lp ]]; then
        uv run --isolated --python 3.13 --with scipy==1.18.1 --with numpy==2.6.0 \
            python3 -B "$src/search/lower.py" > "$build/lower.log"
        cmp "$src/certificates/cover_lower.json" certificates/cover_lower.json
    fi
)
for file in witnesses/*.json certificates/subspace_upper.json; do
    cmp "$file" "$build/$file"
done
if compgen -G "$build/prior_art/*.csv" > /dev/null; then
    for file in prior_art/*.csv; do cmp "$file" "$build/$file"; done
fi
echo "All regenerated artifacts agree byte for byte."
