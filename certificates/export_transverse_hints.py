#!/usr/bin/env python3
"""Generate the three transverse linear inputs from our exact paper arithmetic.

Reads coefficients_check.py and our renderer only. The repository LICENSE covers
this code and data; all defining equations and the inverse are checked in Lean.
"""
import argparse
from contextlib import redirect_stdout
import importlib.util
import io
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BEGIN = '-- BEGIN project-computed transverse hints\n'
END = '-- END project-computed transverse hints\n'


def render():
    def load(name, file):
        spec = importlib.util.spec_from_file_location(name, ROOT / 'certificates' / file)
        mod = importlib.util.module_from_spec(spec)
        with redirect_stdout(io.StringIO()):
            spec.loader.exec_module(mod)
        return mod
    c = load('transverse_paper', 'coefficients_check.py')
    h = load('transverse_renderer', 'export_upper_hints.py')
    comm = [X @ c.C - c.C @ X for X in c.surface]
    lin = [c.D.adj @ M + M.adj @ c.D for M in comm]
    face = [c.E @ M @ c.E for M in lin]
    A = [[c.first(X)[0][a].a for X in c.surface] for a in range(3)]
    def minor(i, j):
        rows = [r for r in range(3) if r != i]
        cols = [r for r in range(3) if r != j]
        return A[rows[0]][cols[0]] * A[rows[1]][cols[1]] - A[rows[0]][cols[1]] * A[rows[1]][cols[0]]
    det = sum((-1)**j * A[0][j] * minor(0, j) for j in range(3))
    assert det
    B = [[(-1)**(i+j) * minor(j, i) / det for j in range(3)] for i in range(3)]
    assert all(sum(B[i][k] * A[k][j] for k in range(3)) == (i == j) for i in range(3) for j in range(3))
    out = BEGIN
    for name, values in [('commHint', comm), ('hHint', lin), ('linearHint', face)]:
        out += f'noncomputable def {name} : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=\n  !['
        out += ',\n    '.join(h.matrix(M) for M in values) + ']\n\n'
    for name, values in [('rankRows', A), ('inverseRows', B)]:
        out += f'noncomputable def {name} : Matrix (Fin 3) (Fin 3) ℂ :=\n  !!['
        out += ';\n      '.join(', '.join(h.scalar(q) for q in row) for row in values) + ']\n\n'
    return out + END


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    path = ROOT / 'lean' / 'Proof' / 'LowerTransverseData.lean'
    s = path.read_text()
    a, b = s.index(BEGIN), s.index(END) + len(END)
    expected = s[:a] + render() + s[b:]
    if args.check:
        if s != expected:
            raise SystemExit('Transverse hints differ from exact generation')
        print('Nine transverse hints and the exact rank/inverse tables match generation.')
    else:
        path.write_text(expected)
        print('Generated transverse hints and inverse; Lean must check all equations.')


if __name__ == '__main__':
    main()
