#!/usr/bin/env python3
"""Run a command with a 2-hour, 8-GiB group guard, four Lean threads and owned cleanup.

Raw output and resource receipts stay in the ignored .build-slot directory.
--memory-gib 12 is reserved for the explicitly authorized final publication check.
"""
import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time
from group_memory import owned

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--memory-gib', type=int, choices=(8, 12), default=8)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if not args.command:
        parser.error('a command is required')
    out = ROOT / '.build-slot' / f'run-{time.time_ns()}-{os.getpid()}'
    out.mkdir(parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS='4', LEAN_LOCAL_GUARD_GIB=str(args.memory_gib))
    env['PATH'] = os.path.expanduser('~/.elan/bin') + os.pathsep + env.get('PATH', '')
    state = {'command': args.command, 'guard_seconds': 7200, 'guard_gib': args.memory_gib,
             'lean_num_threads': 4, 'peak_group_rss_bytes': 0, 'status': 'running'}
    receipt = out / 'receipt.json'
    start = time.monotonic()
    proc = None

    def save():
        state['seconds'] = time.monotonic() - start
        receipt.write_text(json.dumps(state, indent=2) + '\n')

    def cancel(_sig, _frame):
        raise KeyboardInterrupt

    signal.signal(signal.SIGTERM, cancel)
    try:
        with (out / 'stdout.txt').open('wb') as stdout, (out / 'stderr.txt').open('wb') as stderr:
            proc = subprocess.Popen(args.command, cwd=ROOT, env=env, start_new_session=True,
                                    stdout=stdout, stderr=stderr)
            state['process_group'] = proc.pid
            print('Guard receipt:', receipt.relative_to(ROOT), flush=True)
            while True:
                rss = sum(r for _, r in owned(proc.pid))
                state['peak_group_rss_bytes'] = max(state['peak_group_rss_bytes'], rss)
                save()
                if rss > args.memory_gib * 1024**3:
                    state['status'] = 'memory-limit'; break
                if state['seconds'] >= 7200:
                    state['status'] = 'time-limit'; break
                status = proc.poll()
                if status is not None:
                    state.update(status='passed' if status == 0 else 'failed', exit=status)
                    break
                time.sleep(0.25)
    except KeyboardInterrupt:
        state['status'] = 'cancelled'
    except Exception as exc:
        state.update(status='guard-error', error=repr(exc))
    finally:
        if proc is not None:
            # Enumerate only the session created above; signal individual owned PIDs.
            # Per-PID signalling also works in sandboxes that prohibit group-wide signals.
            for sig in (signal.SIGTERM, signal.SIGKILL):
                deadline = time.monotonic() + 2
                while time.monotonic() < deadline:
                    live = owned(proc.pid)
                    if not live:
                        break
                    for pid, _ in reversed(live):
                        try:
                            os.kill(pid, sig)
                        except ProcessLookupError:
                            pass
                    proc.poll()
                    time.sleep(0.05)
            proc.wait()
            state['remaining_live_members'] = [pid for pid, _ in owned(proc.pid)]
            state['cleanup_complete'] = not state['remaining_live_members']
        save()
    if state.get('exit') != 0:
        for name in ('stdout.txt', 'stderr.txt'):
            path = out / name
            if path.exists():
                with path.open('rb') as f:
                    f.seek(max(0, path.stat().st_size - 12000))
                    print(f.read().decode(errors='replace'), file=sys.stderr)
    print(json.dumps(state), flush=True)
    return 0 if (state['status'] == 'passed' and state.get('cleanup_complete')) else 1


if __name__ == '__main__':
    raise SystemExit(main())
