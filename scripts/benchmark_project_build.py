#!/usr/bin/env python3
"""Measure a cold own-project build, retaining only the pinned dependency cache.

Run through scripts/lean_local.py lake env python3 -B. This moves the project's
.lake/build into a fresh output directory, runs lake build, and records sampled
process-group RSS plus OS child peak. The dependency packages/cache are untouched.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--out', type=Path, required=True)
args = parser.parse_args()
out = args.out.resolve()
if out.exists():
    raise SystemExit('Use a fresh output directory')
out.mkdir(parents=True)
import group_memory as mem
state = {'scope': 'Cold own-project build with pinned dependency cache retained',
         'source_commit': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT,
                                                 text=True).strip(),
         'command': ['lake', 'build'], 'peak_group_rss_bytes': 0,
         'guard_seconds': 7200, 'guard_gib': int(os.environ.get('LEAN_LOCAL_GUARD_GIB', '8')), 'process_group': os.getpgrp(),
         'lean_num_threads': os.environ.get('LEAN_NUM_THREADS'),
         'challenge_sha256': hashlib.sha256((ROOT / 'lean/Challenge.lean').read_bytes()).hexdigest()}
cache = ROOT / '.lake/build'
if cache.exists():
    cache.rename(out / 'retained-warm-build')
state['status'] = 'running'
receipt = out / 'receipt.json'
start = time.monotonic()
with (out / 'build-stdout.txt').open('w') as target:
    proc = subprocess.Popen(state['command'], cwd=ROOT, stdout=target, stderr=subprocess.STDOUT)
    state['child_pid'] = proc.pid
    while True:
        pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
        if pid:
            proc.returncode = os.waitstatus_to_exitcode(status)
            state['os_child_max_rss_bytes'] = usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024)
            break
        state['peak_group_rss_bytes'] = max(state['peak_group_rss_bytes'],
                                            sum(r for _, r in mem.owned(os.getpgrp())))
        state['seconds'] = time.monotonic() - start
        receipt.write_text(json.dumps(state, indent=2) + '\n')
        time.sleep(0.25)
state.update(seconds=time.monotonic() - start, exit=proc.returncode,
             status='passed' if proc.returncode == 0 else 'failed')
receipt.write_text(json.dumps(state, indent=2) + '\n')
print(json.dumps(state), flush=True)
raise SystemExit(proc.returncode)
