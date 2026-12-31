#!/usr/bin/env bash
# Run at project root. All outputs go in a disposable workspace.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=1
root=$PWD
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work"/{search,prior_art,witnesses,certificates}
for src in search/*.c; do
    exe=$(basename "$src" .c)
    gcc -O3 -std=c11 -march=native -Wall -Wextra -Werror -Wpedantic "$src" -o "$work/$exe"
done
python3 -I -B search/bin_build.py --out "$work/witnesses"
cp search/cw_products.py "$work/search/"
cp prior_art/cw_inputs.json "$work/prior_art/"
python3 -I -B "$work/search/cw_products.py"
"$work/perm_orbits" 6 >"$work/witnesses/perm_6_4.json"
"$work/perm_orbits" 19 >"$work/witnesses/perm_19_17.json"
"$work/cw_cyclic" 31 12 8 >"$work/cyclic"
"$work/cw_exchange" 4 <prior_art/cw_seed.txt >"$work/candidates"
"$work/cw_walk" prior_art/cw_seed.txt "$work/candidates" 3 150000 123 >"$work/walk"
python3 -I -B - "$work" <<'PY'
import json
import sys
from pathlib import Path
folder=Path(sys.argv[1])
for src in ('cyclic','walk'):
    n,d,w,m,*words=map(int,(folder/src).read_text().split())
    obj=dict(family='cw',n=n,d=d,w=w,size=m,words=words)
    path=folder/'witnesses'/f'cw_{n}_{d}_{w}.json'
    path.write_text(json.dumps(obj,separators=(',',':'))+'\n')
PY
for path in witnesses/*.json; do
    cmp "$path" "$work/$path"
done
echo "All witness files reproduced."
if [[ ${1:-} == --duals ]]; then
    cd "$work"
    python3 -B "$root/search/character_lp.py"
    python3 -B "$root/search/integer_actions.py"
    mapfile -t cases <"$root/search/targets.txt"
    python3 -B "$root/search/triples.py" "${cases[@]}"
    for path in "$root"/certificates/{actions,characters,triple_*}.json; do
        cmp "$path" "certificates/${path##*/}"
    done
    echo "All solver-generated certificates reproduced."
fi
