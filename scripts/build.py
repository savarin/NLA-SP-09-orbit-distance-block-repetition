#!/usr/bin/env python3
"""Build Lake targets with a time cap, in their own process group.

On a shared machine a build must be stoppable: on timeout the whole process group is killed, so no
stray Lean worker keeps running. Output is shortened to the errors and warnings.

Usage: python3 scripts/build.py [--minutes 10] [target ...]
"""

import argparse
import os
import signal
import subprocess
import sys
import time


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--minutes", type=float, default=10.0, help="time cap (default 10)")
    parser.add_argument("targets", nargs="*", help="Lake targets (default: the lakefile's)")
    args = parser.parse_args()
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    start = time.time()
    proc = subprocess.Popen(["lake", "build", *args.targets], env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, start_new_session=True)
    try:
        output, _ = proc.communicate(timeout=args.minutes * 60)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.wait()
        print(f"TIMEOUT after {time.time() - start:.0f} s; process group {proc.pid} stopped")
        return 4
    kept = [line for line in output.splitlines()
            if not line.startswith(("✔", "⣿")) and "Replayed" not in line]
    print("\n".join(line[:220] for line in kept[-80:]))
    print(f"exit {proc.returncode}, {time.time() - start:.1f} s")
    return proc.returncode


if __name__ == "__main__":
    sys.exit(main())
