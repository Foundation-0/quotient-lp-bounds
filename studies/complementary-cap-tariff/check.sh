#!/usr/bin/env bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
verify=verify_complementary_cap_tariff.py
repo=$(python3 -I -B -c 'import os,sys
sys.path.insert(0,os.getcwd())
from benchmarks import repo_path
print(repo_path())')
export QUOTIENT_LP_REPO="$repo"

python3 -I -B "$verify" > r4-default.txt
python3 -I -O -B "$verify" > r4-optimized.txt
python3 -I -B -W error "$verify" > r4-warnings.txt
cmp r4-default.txt r4-optimized.txt
cmp r4-default.txt r4-warnings.txt
if find . \( -name '__pycache__' -o -name '*.pyc' \) -print -quit | grep -q .; then
    echo "unexpected bytecode in staging" >&2
    exit 1
fi
{
    printf 'CPU only, CUDA_VISIBLE_DEVICES empty, PYTHONDONTWRITEBYTECODE=1\n'
    python3 --version
    printf 'Read-only repository %s\n' "$repo"
    if git --no-optional-locks -C "$repo" rev-parse --verify HEAD 2>/dev/null; then
        printf 'Git HEAD shown above\n'
    fi
    (cd "$repo" && sha256sum certificate.json verify.py verify_independent.py tests/test_verify.py)
    printf '%s\n' 'R4 3/3 PASS, exit 0 and byte-identical stdout' \
        'r4-default.txt    python3 -I -B' 'r4-optimized.txt  python3 -I -O -B' \
        'r4-warnings.txt   python3 -I -B -W error'
    sha256sum r4-default.txt r4-optimized.txt r4-warnings.txt
    printf '%s\n' 'Staged sources, certificates and measured timing snapshots'
    sha256sum *.py check.sh CERTIFICATES.json BENCHMARK.tsv NATIVE.tsv
    printf 'No bytecode cache. Deterministic verification transcript follows.\n'
    cat r4-default.txt
} > VERIFICATION.txt
cat VERIFICATION.txt
