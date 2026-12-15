#!/usr/bin/env python3
"""Check public ancestry and exclusion of all recorded outside-data blob versions."""
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
BASE = 'a83ed8a0bb312c4aad6c14d7960b1a9b2e6fcfd5'

def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()

def main():
    entries = json.loads((ROOT / 'certificates/excluded-data-blobs.json').read_text())
    lineage = git('rev-list', '--parents', BASE + '..public').splitlines()
    if len(lineage) != 1 or lineage[0].split()[1:] != [BASE]:
        raise SystemExit('public must have exactly one commit after the pinned template')
    reachable = {line.split()[0] for line in git('rev-list', '--objects', 'public').splitlines()}
    bad = {e['blob'] for e in entries} & reachable
    if bad:
        raise SystemExit('Outside-data blobs reachable: ' + ','.join(sorted(bad)))
    print(json.dumps({'template_parent': BASE, 'commits_after_template': 1,
                      'old_data_file_versions': len(entries),
                      'distinct_old_data_blobs': len({e['blob'] for e in entries}),
                      'reachable_old_data_blobs': len(bad)}, indent=2))

if __name__ == '__main__':
    main()
