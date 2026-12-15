#!/usr/bin/env python3
"""Measure one clean project build and one dual-kernel Comparator under lean_local.py.

Pinned dependency caches remain; own project artifacts are moved aside. This command
never fetches packages, changes proof sources, invokes mutation controls or publishes.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from group_memory import owned

ROOT = Path(__file__).resolve().parents[1]


def input_pins():
    names = subprocess.check_output(['git', 'ls-files', '-z'], cwd=ROOT).decode().split('\0')
    selected = [name for name in names if name and Path(name).name != '.env' and
                (name.startswith(('lean/', 'scripts/', 'certificates/')) or
                 name in ('comparator.json', 'lakefile.toml', 'lake-manifest.json',
                          'lean-toolchain', 'formalization.yaml')) and
                name not in ('certificates/public-validation.json', 'certificates/validation.json')]
    return {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in sorted(selected)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    if os.environ.get('LEAN_NUM_THREADS') != '4' or os.environ.get('LEAN_LOCAL_GUARD_GIB') != '12':
        parser.error('Run the authorized final check through lean_local.py --memory-gib 12')
    if subprocess.check_output(['git', 'status', '--porcelain'], cwd=ROOT):
        parser.error('Start from a clean public tree')
    branch = subprocess.check_output(['git', 'branch', '--show-current'], cwd=ROOT, text=True).strip()
    if branch != 'public':
        parser.error('The final check must run on public')
    out = args.out.resolve()
    if out.exists():
        parser.error('Use a fresh output directory')
    out.mkdir(parents=True)
    pins = input_pins()
    state = {'scope': 'Clean project build and one real Comparator with both kernels',
             'dependency_cache': 'retained pinned dependencies; no OS cache flush',
             'host': {'system': sys.platform, 'cpu_quota': 'not restricted; four Lean threads'},
             'guard_seconds': 7200, 'guard_gib': 12, 'lean_threads': 4,
             'rss_scope': 'Owned process-group RSS sampled every 0.25 seconds',
             'input_sha256': pins, 'phases': [], 'status': 'running'}
    receipt = out / 'receipt.json'
    started = time.monotonic()

    def save():
        state['total_seconds'] = time.monotonic() - started
        receipt.write_text(json.dumps(state, indent=2) + '\n')

    def run(name, command):
        phase = {'phase': name, 'command': command, 'peak_group_rss_bytes': 0, 'status': 'running'}
        state['phases'].append(phase)
        begin = time.monotonic()
        print('Starting ' + name, flush=True)
        with (out / (name + '.txt')).open('wb') as target:
            child = subprocess.Popen(command, cwd=ROOT, stdout=target, stderr=subprocess.STDOUT)
            while True:
                phase['peak_group_rss_bytes'] = max(phase['peak_group_rss_bytes'],
                                                   sum(r for _, r in owned(os.getpgrp())))
                pid, status, usage = os.wait4(child.pid, os.WNOHANG)
                phase['seconds'] = time.monotonic() - begin
                if pid:
                    child.returncode = os.waitstatus_to_exitcode(status)
                    phase.update(exit=child.returncode,
                                 os_child_max_rss_bytes=usage.ru_maxrss * (1 if sys.platform == 'darwin' else 1024),
                                 status='passed' if child.returncode == 0 else 'failed')
                    save()
                    break
                save()
                time.sleep(0.25)
        if child.returncode:
            state['status'] = 'failed'; save()
            raise RuntimeError(name + ' failed; see ignored transcript')
        print(name + ' passed: ' + str(phase['seconds']) + ' seconds', flush=True)

    run('import-order', ['python3', '-B', 'scripts/order_builds.py', '--check'])
    build = ROOT / '.lake' / 'build'
    if build.exists():
        build.rename(out / 'retained-project-build')
    run('cold-project-build', ['lake', 'build'])
    run('boundary-and-axioms', ['python3', '-B', 'scripts/check_boundary.py'])
    run('comparator-both-kernels', ['bash', 'scripts/run_comparator.sh'])
    text = (out / 'comparator-both-kernels.txt').read_text()
    required = ['nanoda kernel accepts the solution',
                'Lean default kernel accepts the solution', 'Your solution is okay']
    if not all(message in text for message in required):
        raise RuntimeError('One of the two kernel acceptance messages is absent')
    config = json.loads((ROOT / 'comparator.json').read_text())
    state.update(kernels_accepted=['nanoda', 'Lean default kernel'],
                 selected_theorems=config['theorem_names'], permitted_axioms=config['permitted_axioms'])
    if input_pins() != pins:
        raise RuntimeError('Validated inputs changed during the run')
    state.update(status='passed', input_hashes_unchanged=True,
                 peak_group_rss_bytes=max(p['peak_group_rss_bytes'] for p in state['phases']))
    save()
    print('Clean build and dual-kernel Comparator passed.', flush=True)


if __name__ == '__main__':
    main()
