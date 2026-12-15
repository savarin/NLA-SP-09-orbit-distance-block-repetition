#!/usr/bin/env python3
"""Compute the flat second-variation hints from our exact paper arithmetic.

Reads only coefficients_check.py and our upper-hint renderer. The repository
LICENSE covers the code and generated matrices. Lean checks every identity.
"""
import argparse
from contextlib import redirect_stdout
import importlib.util
import io
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BEGIN = '-- BEGIN project-computed lower flat hints\n'
END = '-- END project-computed lower flat hints\n'


def render():
    def load(name, file):
        spec = importlib.util.spec_from_file_location(name, ROOT / 'certificates' / file)
        mod = importlib.util.module_from_spec(spec)
        with redirect_stdout(io.StringIO()):
            spec.loader.exec_module(mod)
        return mod
    c = load('lower_paper_arithmetic', 'coefficients_check.py')
    h = load('lower_hint_renderer', 'export_upper_hints.py')
    X = c.Xstar
    M = X @ c.C - c.C @ X
    J = (X @ M - M @ X) * c.r(1, 2)
    H1 = c.D.adj @ M + M.adj @ c.D
    H2 = M.adj @ M + c.D.adj @ J + J.adj @ c.D
    S = H2 + (H1 @ c.F @ H1) * c.r(13, 23)
    Q = c.E @ S @ c.E
    assert Q == Q.adj and c.E @ Q @ c.E == Q
    assert c.measure(Q) == c.Q(c.r(1, 52))
    out = BEGIN
    for name, M in [('flatXHint', X), ('flatJHint', J), ('flatH2Hint', H2), ('flatSHint', S), ('flatQHint', Q)]:
        out += f'noncomputable def {name} : Matrix (Fin 3) (Fin 3) ℂ :=\n  {h.matrix(M)}\n\n'
    return out + END


def render_linear():
    spec = importlib.util.spec_from_file_location('lower_linear_arithmetic', ROOT / 'certificates' / 'coefficients_check.py')
    c = importlib.util.module_from_spec(spec)
    with redirect_stdout(io.StringIO()):
        spec.loader.exec_module(c)
    spec = importlib.util.spec_from_file_location('lower_linear_renderer', ROOT / 'certificates' / 'export_upper_hints.py')
    h = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(h)
    Z = c.rho @ c.D.adj
    gradient = c.C @ Z - Z @ c.C - Z.adj @ c.C.adj + c.C.adj @ Z.adj
    assert gradient == c.O
    return ('-- BEGIN project-computed stationary hint\n'
        + 'noncomputable def rhoDStarHint : Matrix (Fin 3) (Fin 3) ℂ :=\n  '
        + h.matrix(Z) + '\n\nnoncomputable def CHint : Matrix (Fin 3) (Fin 3) ℂ :=\n  '
        + h.matrix(c.C) + '\n-- END project-computed stationary hint\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--linear', action='store_true')
    args = parser.parse_args()
    path = ROOT / 'lean' / 'Proof' / ('LowerStationarity.lean' if args.linear else 'LowerSecondVariation.lean')
    begin = '-- BEGIN project-computed stationary hint\n' if args.linear else BEGIN
    end = '-- END project-computed stationary hint\n' if args.linear else END
    source = path.read_text()
    a = source.index(begin)
    b = source.index(end, a) + len(end)
    expected = source[:a] + (render_linear() if args.linear else render()) + source[b:]
    if args.check:
        if source != expected:
            raise SystemExit('Lower flat hints differ from exact generation')
        print('Stationary hint matches exact arithmetic; gradient is zero.' if args.linear else
              'Five lower flat hints match exact arithmetic; trace is 1/52.')
    else:
        path.write_text(expected)
        print('Generated five flat hints; every identity must be checked in Lean.')


if __name__ == '__main__':
    main()
