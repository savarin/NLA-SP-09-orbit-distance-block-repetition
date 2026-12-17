#!/usr/bin/env python3
"""Replay SP-09's certificate modules sequentially in Lean's default kernel.

Usage, from the repository root after `lake build`:
    lake env python3 -B scripts/checks/replay_certificate.py
This is Lean's own checker, not an independent implementation such as NanoDa.
"""
from pathlib import Path
import subprocess
import time

root = Path(__file__).resolve().parents[2]
modules = ['Proof.' + p.stem for p in sorted((root / 'lean' / 'Proof').glob('Rigidity*.lean'))
           if p.stem != 'Rigidity']
started = time.monotonic()
for module in modules:
    before = time.monotonic()
    proc = subprocess.run(['leanchecker', '--verbose', module], cwd=root,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, end='', flush=True)
    print(f'{module}: exit={proc.returncode}, seconds={time.monotonic() - before:.3f}', flush=True)
    if proc.returncode:
        raise SystemExit(proc.returncode)
print(f'Certificate module replay completed: {len(modules)} modules, '
      f'{time.monotonic() - started:.3f} seconds.', flush=True)
