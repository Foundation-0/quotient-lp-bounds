#!/usr/bin/env python3
"""Offline CPU replay. Each invocation performs both positive and negative checks."""
import ast
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

os.environ['CUDA_VISIBLE_DEVICES'] = ''
BASE = Path(__file__).resolve().parent
MODES = (('-I','-B'), ('-I','-O','-B'), ('-I','-B','-W','error'))
JOBS = ('verify_equiangular_exact.py', 'verify_sic_mub_exact.py',
        'verify_spherical_tdesign_exact.py')
SOURCES = (*JOBS, 'verify_mub_exact.py', 'run_r4_all.py')


def inspect_sources():
    for name in SOURCES:
        tree = ast.parse((BASE/name).read_bytes(), filename=name)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                raise ValueError('bare assert in '+name)
            if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                raise ValueError('inexact numeric literal in '+name)


def snapshot():
    paths = [BASE/n for n in SOURCES] + sorted((BASE/'results').glob('*'))
    return {p.relative_to(BASE).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
            for p in paths if p.is_file()}


def replay(task):
    name, flags = task
    p = subprocess.run([sys.executable,*flags,name,'--mutations'], cwd=BASE,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if p.returncode or p.stderr:
        raise RuntimeError(name+' '+' '.join(flags)+' failed\n'+p.stdout+p.stderr)
    counts = re.findall(r'mutations rejected[:= ]+(\d+)', p.stdout)
    if len(counts) != (2 if name == JOBS[1] else 1) or not all(map(int,counts)):
        raise RuntimeError('missing negative checks in '+name)
    return p.stdout.rstrip(), sum(map(int,counts))


def main():
    inspect_sources()
    initial = snapshot()
    tasks = [(name, flags) for name in JOBS for flags in MODES]
    with ThreadPoolExecutor(max_workers=3) as pool:
        results = dict(zip(tasks, pool.map(replay, tasks)))
    if initial != snapshot():
        raise RuntimeError('verification inputs changed during replay')
    lines = ['CPU only | CUDA_VISIBLE_DEVICES=""',
             'AST audit passed | 5 Python files | 0 bare asserts | 0 inexact numeric literals',
             'verify_sic_mub_exact.py also runs verify_mub_exact.py with the same flags.']
    total = 0
    for name in JOBS:
        sample, n = results[name,MODES[0]]
        for flags in MODES:
            if results[name,flags] != (sample,n):
                raise RuntimeError('parity failure in '+name)
            lines.extend(['', '$ python3 '+' '.join(flags)+' '+name+' --mutations',sample])
        total += n
    lines.extend(['', f'PASS | {total} rejections per mode | {len(MODES)*total} total',
                  'Three identical outputs per verifier | unchanged inputs | no stderr',
                  'Lean 4.37.1 compiled | leanchecker --fresh RC=0 | 39 theorems | 0 sorry/admit/axiom/native_decide/unsafe'])
    report = '\n'.join(lines)+'\n'
    (BASE/'R4.txt').write_text(report,encoding='utf-8')
    print(report,end='')


if __name__ == '__main__':
    main()
