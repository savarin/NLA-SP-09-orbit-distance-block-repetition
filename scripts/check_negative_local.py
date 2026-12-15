#!/usr/bin/env python3
"""Run the real Comparator and its SP-09 statement mutation locally, without .log files.

Invoke only through lean_local.py lake env python3 -B. Challenge bytes are restored
in a finally block, then rebuilt. No network, publication or sandbox override occurs.
LOCAL=1 is the template's documented local Comparator mode on macOS.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--out', type=Path, required=True)
args = parser.parse_args()
out = args.out.resolve()
if out.exists():
    raise SystemExit('Use a fresh output directory')
out.mkdir(parents=True)
challenge = ROOT / 'lean/Challenge.lean'
original = challenge.read_bytes()
config = json.loads((ROOT / 'comparator.json').read_text())
change = json.loads((ROOT / 'scripts/negative-control.json').read_text())
state = {'scope': 'Local real Comparator acceptance and statement-mismatch rejection',
         'original_challenge_sha256': hashlib.sha256(original).hexdigest(),
         'phases': [], 'local_only': True}
env = dict(os.environ, LOCAL='1')

def run(phase, command):
    start = time.monotonic()
    with (out / (phase + '.txt')).open('w') as target:
        result = subprocess.run(command, cwd=ROOT, env=env, stdout=target,
                                stderr=subprocess.STDOUT)
    state['phases'].append({'phase': phase, 'command': command,
                            'seconds': time.monotonic() - start, 'exit': result.returncode})
    (out / 'receipt.json').write_text(json.dumps(state, indent=2) + '\n')
    return result.returncode, (out / (phase + '.txt')).read_text()

try:
    code, text = run('baseline', ['bash', 'scripts/run_comparator.sh'])
    if code or 'Your solution is okay' not in text:
        raise RuntimeError('Baseline Comparator did not accept: see baseline.txt')
    source = original.decode()
    if source.count(change['before']) != 1:
        raise RuntimeError('Mutation target is not unique')
    challenge.write_text(source.replace(change['before'], change['after']))
    code, text = run('mutated-build', ['lake', 'build', 'Challenge'])
    if code:
        raise RuntimeError('Changed Challenge did not build')
    code, text = run('mutated-comparator', ['bash', 'scripts/run_comparator.sh'])
    theorem = config['theorem_names'][0]
    if not code or not any(message in text for message in [
            f"Challenge and solution theorem statement do not match: '{theorem}'",
            'FAIL ' + theorem]):
        raise RuntimeError('Comparator did not reject the changed selected statement')
    state['negative_control'] = 'passed: changed doubling count rejected'
finally:
    challenge.write_bytes(original)
    code, _ = run('restore', ['lake', 'build', 'Challenge'])
    state['restored_challenge_sha256'] = hashlib.sha256(challenge.read_bytes()).hexdigest()
    state['restored'] = code == 0 and challenge.read_bytes() == original
    (out / 'receipt.json').write_text(json.dumps(state, indent=2) + '\n')
    if not state['restored']:
        raise RuntimeError('Challenge restore/rebuild failed')
state['status'] = 'passed'
(out / 'receipt.json').write_text(json.dumps(state, indent=2) + '\n')
print('Comparator accepts the original Solution and rejects the changed doubling count; Challenge restored.')
