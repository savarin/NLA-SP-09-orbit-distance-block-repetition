#!/usr/bin/env python3
"""Build heavy certificate phases serially under the shared helper's 8-GiB limit.

Usage: python3 -B scripts/lean_local.py python3 -B scripts/build_certificate.py
Every child remains in the helper's bounded process group. No cache download is attempted here.
"""
from pathlib import Path
import subprocess
import time

root = Path(__file__).resolve().parents[1]
modules = [f'Proof.RigidityPositivity{i}' for i in range(3)]
modules += [f'Proof.RigidityGram{i}' for i in range(3)]
modules += ['Proof.RigidityKernel']
modules += [f'Proof.RigidityTraceRows{i}' for i in range(3)]
modules += ['Proof.RigidityTraceAggregate']
started = time.monotonic()
for module in modules + [None]:
    command = ['lake', 'build'] + ([module] if module else [])
    before = time.monotonic()
    print('Building ' + (module or 'the full project'), flush=True)
    subprocess.run(command, cwd=root, check=True)
    print(f'Phase completed in {time.monotonic() - before:.3f} seconds.', flush=True)
print(f'Phased build completed in {time.monotonic() - started:.3f} seconds.', flush=True)
