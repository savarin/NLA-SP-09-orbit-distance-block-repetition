#!/usr/bin/env python3
"""Maintain a private-import spine that serializes project Lean compilation.

The imports impose scheduling dependencies, not additional proof assumptions.
Challenge stays Mathlib-only. The initial import barrier builds every required
Mathlib dependency before the numeric certificate modules become eligible.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
ORDER = json.loads((ROOT / 'scripts' / 'build_order.json').read_text())['modules']
PREVIOUS = dict(zip(ORDER[1:], ORDER[:-1]))
IMPORT = re.compile(r'^(?:public )?import ([A-Za-z0-9_.]+)$', re.M)
IMPORT_LINE = re.compile(r'^(?:public |private )?import\b[^\n]*$', re.M)
MARK = '-- Build-order dependency: one project compiler at a time on four-worker runners.\n'


def source_imports(text):
    lines = IMPORT_LINE.findall(text)
    if any(IMPORT.fullmatch(line) is None for line in lines):
        raise ValueError('Use one module per import line, without trailing comments')
    return IMPORT.findall(text)


def decorate(stem, text):
    if stem not in PREVIOUS:
        return text
    wanted = 'Proof.' + PREVIOUS[stem]
    if wanted in source_imports(text):
        return text
    matches = list(IMPORT.finditer(text))
    if not matches:
        raise ValueError('No import block in ' + stem)
    at = matches[-1].end()
    return text[:at] + '\n' + MARK + 'import ' + wanted + text[at:]


def check():
    if ORDER[-1] != 'Main':
        raise ValueError('Main must remain the final chain node waited on by the roots')
    proof_dir = ROOT / 'lean' / 'Proof'
    files = {'.'.join(p.relative_to(proof_dir).with_suffix('').parts)
             for p in proof_dir.rglob('*.lean') if p.name != '.env'}
    if files != set(ORDER):
        raise ValueError({'unlisted': sorted(files-set(ORDER)), 'missing': sorted(set(ORDER)-files)})
    other_sources = {str(p.relative_to(ROOT / 'lean')) for p in
                     (ROOT / 'lean').rglob('*.lean') if p.name != '.env' and
                     not p.is_relative_to(proof_dir)}
    if other_sources != {'Proof.lean', 'Challenge.lean', 'Solution.lean'}:
        raise ValueError('Unscheduled project modules: ' + repr(other_sources))
    positions = {name: i for i, name in enumerate(ORDER)}
    all_mathlib = set()
    for name in ORDER:
        source = (ROOT / 'lean' / 'Proof' / (name.replace('.', '/') + '.lean')).read_text()
        imports = source_imports(source)
        if name in PREVIOUS and 'Proof.' + PREVIOUS[name] not in imports:
            raise ValueError('Missing scheduling edge in ' + name)
        for dep in imports:
            if dep in {'Proof', 'Solution', 'Challenge'}:
                raise ValueError('Proof child imports a project root: ' + name + ' -> ' + dep)
            if dep.startswith('Proof.') and positions[dep[6:]] >= positions[name]:
                raise ValueError('Cycle/backwards edge: ' + name + ' -> ' + dep)
            if dep == 'Mathlib' or dep.startswith('Mathlib.'):
                all_mathlib.add(dep)
    for root_module in ['Proof', 'Solution', 'Challenge']:
        for dep in source_imports((ROOT / 'lean' / (root_module + '.lean')).read_text()):
            if dep == 'Mathlib' or dep.startswith('Mathlib.'):
                all_mathlib.add(dep)
    barrier = (ROOT / 'lean' / 'Proof' / 'RigidityBuildImports.lean').read_text()
    if not all_mathlib <= set(source_imports(barrier)):
        raise ValueError('Mathlib imports absent from scheduling barrier: ' +
                         repr(sorted(all_mathlib-set(source_imports(barrier)))))
    if 'Proof.Main' not in source_imports((ROOT / 'lean' / 'Proof.lean').read_text()):
        raise ValueError('Proof root must wait for Main')
    if 'Proof' not in source_imports((ROOT / 'lean' / 'Solution.lean').read_text()):
        raise ValueError('Solution must wait for Proof')
    if any(not x.startswith('Mathlib.') for x in
           source_imports((ROOT / 'lean' / 'Challenge.lean').read_text())):
        raise ValueError('Challenge must remain Mathlib-only')
    print('Import DAG checked: ' + str(len(ORDER)) + ' Proof modules form a dependency chain.')
    print('Maximum simultaneously eligible Proof compilation nodes: 1.')
    print('Challenge is independent; Proof root and Solution wait for the chain.')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.write:
        for name in ORDER:
            path = ROOT / 'lean' / 'Proof' / (name.replace('.', '/') + '.lean')
            before = path.read_text()
            after = decorate(name, before)
            if after != before:
                path.write_text(after)
    check()


if __name__ == '__main__':
    main()
