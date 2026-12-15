#!/usr/bin/env python3
"""Render small intermediate matrices from the project's Sections 3-4 exact replay.

Only coefficients_check.py (our paper arithmetic) is read; no old rigidity data
or reconstruction script is involved. Every emitted equality is proved in Lean.
"""
import argparse
from contextlib import redirect_stdout
from fractions import Fraction
import importlib.util
import io
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BEGIN = '-- BEGIN project-computed upper input hints\n'
END = '-- END project-computed upper input hints\n'


def scalar(x):
    x = Fraction(x)
    return str(x.numerator) if x.denominator == 1 else f'({x.numerator} / {x.denominator} : ℂ)'


def coeff(q):
    if not q.b:
        return scalar(q.a)
    if not q.a:
        return f'({scalar(q.b)} * iSqrt3)'
    return f'({scalar(q.a)} + {scalar(q.b)} * iSqrt3)'


def matrix(M):
    rows = []
    weights = [5, 2, 1]
    roots = ['q5', 'q2', '1']
    for i in range(3):
        row = []
        for j in range(3):
            q = M[i][j]
            if i == j:
                value = coeff(q)
            elif q.a == q.b == 0:
                value = '0'
            else:
                value = coeff(q * Fraction(1, weights[j]))
                for k in [i, j]:
                    if roots[k] != '1':
                        value = f'({value} * {roots[k]})'
            row.append(value)
        rows.append(',\n      '.join(row))
    return '!![' + ';\n      '.join(rows) + ']'


def render():
    spec = importlib.util.spec_from_file_location('sp09_paper_arithmetic', ROOT / 'certificates' / 'coefficients_check.py')
    mod = importlib.util.module_from_spec(spec)
    with redirect_stdout(io.StringIO()):
        spec.loader.exec_module(mod)
    Ms = [L + N + X @ mod.C - mod.C @ X for X, L, N in mod.p]
    Hs = [mod.D.adj @ M + M.adj @ mod.D for M in Ms]
    out = BEGIN
    for name, values in [('inputMHint', Ms), ('inputHHint', Hs)]:
        out += f'noncomputable def {name} : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=\n  !['
        out += ',\n    '.join(matrix(M) for M in values) + ']\n\n'
    return out + END


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = ROOT / 'lean' / 'Proof' / 'UpperInputs.lean'
    source = path.read_text()
    start = source.index(BEGIN)
    finish = source.index(END, start) + len(END)
    expected = source[:start] + render() + source[finish:]
    if args.check:
        if source != expected:
            raise SystemExit('Upper input hints differ; regenerate and rebuild')
        print('Upper input hints match the exact paper arithmetic.')
    else:
        path.write_text(expected)
        print('Rendered 8 intermediate 3-by-3 matrices; Lean must check every equality.')


if __name__ == '__main__':
    main()
