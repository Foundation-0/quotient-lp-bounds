#!/bin/bash
# Rebuild without changing any certified files. Python 3.12 or later.
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
sha256sum --check --quiet DATA_SHA256SUMS
(cd codes && sha256sum --check --quiet SHA256SUMS)
python3 -I -B -W error verify_spherical_codes.py > /dev/null
python3 -I -B -W error audit_release.py
echo "Verification and release audit passed"
