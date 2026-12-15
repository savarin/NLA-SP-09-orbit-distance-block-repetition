#!/usr/bin/env python3
"""Export completed proof roots and measure both Palomar kernel commands.

Run through scripts/lean_local.py lake env python3 -B scripts/check_rigidity_kernels.py.
The outer bounded helper retains its 2-hour guard and default 8-GiB cap and cleanup.
Outputs default to .build-slot/kernel-audit/; --out must select a fresh directory.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument('--out', type=Path, default=ROOT / '.build-slot' / 'kernel-audit')
parser.add_argument('--export-only', action='store_true')
parser.add_argument('--nanoda-only', action='store_true',
                    help='Check the full export in NanoDa; record Lean replay separately')
parser.add_argument('--existing-export', type=Path)
parser.add_argument('--modules', nargs='+', default=[
    'Proof.Rigidity', 'Proof.RigidityKernel', 'Proof.RigidityModel', 'Proof.RigidityRepresentation',
    'Proof.UpperBound', 'Proof.LowerEnergy'])
parser.add_argument('--roots', nargs='+', default=[
    'Proof.rigidity_value', 'Proof.rigidity_optimizers', 'Proof.doubled_upper_bound',
    *['Proof.UpperGeometry.' + name for name in [
        'E_idempotent', 'E_trace', 'reference_gram', 'rho_star', 'rho_trace',
        'E_vProjection', 'input_linear_zero']],
    'Proof.RigidityCertificate.MatrixUnits.represented_conjugation',
    *['Proof.' + name for name in [
        'LowerSequence.countersequence_in_slice', 'LowerAmplified.pure_flat_trace',
        'LowerTaylor.residual_error', 'LowerTaylor.gram_error',
        'LowerCompression.remainder_order', 'LowerCompression.necessary_order',
        'LowerPartialTrace.compressed_linear_zero', 'LowerEnergy.rate_of_trace_energy',
        'LowerObstruction.matching_obstruction_pos']],
    'Proof.RigidityCertificate.Kernel.relations_span',
    'Proof.RigidityCertificate.Model.reference_relations_vanish',
    *['Proof.RigidityCertificate.Representation.' + name for name in [
        'reference_words_linearIndependent', 'reconstruct_coordinates', 'represented_one',
        'represented_letter', 'represented_word', 'represented_mul', 'represented_star']]])
args = parser.parse_args()
OUT = args.out.resolve()
if (OUT / 'receipt.json').exists():
    parser.error('Receipt already exists; select a fresh --out directory')
OUT.mkdir(parents=True, exist_ok=True)
BIN = Path(subprocess.check_output(['elan', 'which', 'lean'], text=True).strip()).parent
import group_memory as MEM
RECEIPT = OUT / 'receipt.json'
state = {'pid': os.getpid(), 'process_group': os.getpgrp(), 'phases': [],
         'scope': 'Transitive exported closure, not scoped replay with imported declarations trusted',
         'roots': args.roots, 'modules': args.modules,
         'toolchain_bin': str(BIN), 'guard_gib': int(os.environ.get('LEAN_LOCAL_GUARD_GIB', '8')), 'guard_seconds': 7200}


def save():
    RECEIPT.write_text(json.dumps(state, indent=2) + '\n')


def run(phase, cmd, stdout_path):
    entry = {'phase': phase, 'command': list(map(str, cmd)), 'status': 'running',
             'stdout': str(stdout_path.relative_to(ROOT)), 'peak_group_rss_bytes': 0}
    state['phases'].append(entry)
    started = time.monotonic()
    print('Starting ' + phase, flush=True)
    with stdout_path.open('w') as out, (OUT / (phase + '-stderr.txt')).open('w') as err:
        proc = subprocess.Popen(cmd, cwd=ROOT, stdout=out, stderr=err)
        entry['child_pid'] = proc.pid
        save()
        while True:
            pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
            if pid:
                proc.returncode = os.waitstatus_to_exitcode(status)
                entry['os_child_max_rss_bytes'] = usage.ru_maxrss * (
                    1 if sys.platform == 'darwin' else 1024)
                break
            entry['peak_group_rss_bytes'] = max(entry['peak_group_rss_bytes'],
                                               sum(r for _, r in MEM.owned(os.getpgrp())))
            entry['seconds'] = time.monotonic() - started
            save()
            time.sleep(0.25)
        entry.update(exit=proc.returncode, seconds=time.monotonic() - started,
                     status='passed' if proc.returncode == 0 else 'failed')
        save()
    print(json.dumps(entry), flush=True)
    if proc.returncode:
        print((OUT / (phase + '-stderr.txt')).read_text()[-6000:], flush=True)
        raise SystemExit(proc.returncode)


export = args.existing_export.resolve() if args.existing_export else OUT / 'rigidity.ndjson'
if args.existing_export:
    state['existing_export'] = str(export.relative_to(ROOT))
else:
    run('export', [BIN / 'leanexport', *args.modules, '--', *state['roots']], export)
state['export_bytes'] = export.stat().st_size
state['export_sha256'] = hashlib.file_digest(export.open('rb'), 'sha256').hexdigest()
if args.export_only:
    state['status'] = 'exported-only'
    save()
    raise SystemExit(0)
config = OUT / 'nanoda.json'
config.write_text(json.dumps({'use_stdin': False, 'export_file_path': str(export),
    'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
    'unpermitted_axiom_hard_error': True, 'num_threads': 4,
    'nat_extension': True, 'string_extension': True}, indent=2) + '\n')
save()
run('nanoda', [BIN / 'nanoda_bin', config], OUT / 'nanoda-stdout.txt')
if args.nanoda_only:
    state['status'] = 'nanoda-passed-lean-not-run'
    save()
    print('NanoDa accepted the full export; Lean replay was not requested.', flush=True)
    raise SystemExit(0)
run('lean', [BIN / 'leanchecker', '--from-export', export], OUT / 'lean-stdout.txt')
state['status'] = 'passed'
save()
print('Both kernels accepted the selected complete export.', flush=True)
