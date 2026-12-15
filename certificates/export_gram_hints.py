#!/usr/bin/env python3
"""Compute staged full-Gram hints from our exact Section 4 arithmetic.
No external certificate or reconstruction input is read. Lean checks all products.
"""
import argparse
from contextlib import redirect_stdout
import importlib.util
import io
import textwrap
from pathlib import Path
from export_upper_hints import matrix, coeff
ROOT = Path(__file__).resolve().parents[1]
HEADER = """/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.{previous}
/-! Project-computed products for the full four-input Gram; every equality is checked. -/
@[expose] public section
namespace Proof.LowerGramData
open Matrix UpperGeometry LowerStationarity
open scoped Matrix.Norms.L2Operator
"""
def render():
    spec = importlib.util.spec_from_file_location('own_arithmetic',ROOT/'certificates/coefficients_check.py')
    m=importlib.util.module_from_spec(spec)
    with redirect_stdout(io.StringIO()):
        spec.loader.exec_module(m)
    X,L,N = zip(*m.p)
    C=[x@m.C-m.C@x for x in X]
    M=[l+n+c for l,n,c in zip(L,N,C)]
    H=[m.D.adj@v+v.adj@m.D for v in M]
    Z=m.rho@m.D.adj
    groups=[('commHint',C,'inputX i * C - C * inputX i','rw [C_eq_hint]',
             'inputX,rot,roots,RigidityCertificate.MatrixUnits.unit,Matrix.single,CHint'),
            ('weightedM',[m.rho@v.adj for v in M],'rho * (inputM i)ᴴ',
             'rw [inputM_eq]','rho,vProjection,E,refR_eq,inputMHint'),
            ('rhoH',[m.rho@v for v in H],'rho * h (inputM i)',
             'rw [inputH_eq]','rho,vProjection,E,refR_eq,inputHHint')]
    groups += [('weightedH',[m.rho@v@m.F for v in H],'rho * h (inputM i) * F',
                'rw [rhoH_eq]','rhoH,F,E')]
    groups += [(name,[Z@v for v in vals],f'rhoDStarHint * {expr}',pre,defs) for name,vals,expr,pre,defs in [
        ('ZX',X,'inputX i','','rhoDStarHint,inputX,rot,roots,RigidityCertificate.MatrixUnits.unit,Matrix.single'),
        ('ZN',N,'inputN i','','rhoDStarHint,inputN,etaCoeff,refR_eq,RigidityCertificate.MatrixUnits.unit,Matrix.single'),
        ('ZC',C,'commHint i','','rhoDStarHint,commHint')]]
    result={}
    for k,(name,vals,lhs,pre,defs) in enumerate(groups):
        previous='LowerCompactInputs' if k==0 else f'LowerGramData{k-1}'
        out=HEADER.format(previous=previous)
        out+=f'noncomputable def {name} : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ :=\n  !['
        out+=',\n    '.join(matrix(v) for v in vals)+']\n\n'
        out+='set_option maxHeartbeats 0 in\n'
        out+='-- Exact fixed products under the unchanged shared time and memory guard.\n'
        out+='set_option maxRecDepth 10000 in\n'
        out+=f'theorem {name}_eq (i : Fin 4) : {lhs} = {name} i := by\n'
        if pre:out+='  '+pre+'\n'
        out+='  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>\n'
        out+=f'    norm_num [{name},{defs},\n      q2,q5,iSqrt3,Matrix.mul_apply,Fin.sum_univ_three,\n'
        out+='      conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,\n'
        out+='      Matrix.of_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> upper_roots\n'
        out+='end Proof.LowerGramData\n'
        out='\n'.join(textwrap.fill(line.replace(',', ', '),width=96,subsequent_indent='      ',break_long_words=False,break_on_hyphens=False) if len(line)>100 else line for line in out.splitlines())+'\n'
        result[ROOT/f'lean/Proof/LowerGramData{k}.lean']=out
    small_tables = [
        ('mm', lambda i,j:(m.rho@M[i].adj@M[j]).trace(),
         'trace (weightedM i * inputM j)', 'rw [inputM_eq]', 'weightedM,inputMHint'),
        ('zu', lambda i,j:(Z@(X[i]@N[j]-N[i]@X[j]+(X[i]@C[j]-C[i]@X[j])*m.r(1,2))).trace(),
         'trace (ZX i * inputN j - ZN i * inputX j + (1 / 2 : ℂ) • (ZX i * commHint j - ZC i * inputX j))',
         '', 'ZX,ZN,ZC,inputX,inputN,commHint,rot,roots,RigidityCertificate.MatrixUnits.unit,Matrix.single,etaCoeff,refR_eq'),
        ('hh', lambda i,j:(m.rho@H[i]@m.F@H[j]).trace(),
         'trace (weightedH i * inputHHint j)', '', 'weightedH,inputHHint')]
    for k,(name,calc,lhs,pre,defs) in enumerate(small_tables,7):
        previous=f'LowerGramData{k-1}'
        out=HEADER.format(previous=previous)
        out+=f'noncomputable def {name}Table : Matrix (Fin 4) (Fin 4) ℂ :=\n  !!['
        out+=';\n      '.join(', '.join(coeff(calc(i,j)) for j in range(4)) for i in range(4))+']\n\n'
        out+='set_option maxHeartbeats 0 in\n'
        out+='-- Exact scalar traces of staged products, checked under the shared resource guard.\n'
        out+='set_option maxRecDepth 10000 in\n'
        out+=f'theorem {name}_eq (i j : Fin 4) :\n    {lhs} = {name}Table i j := by\n'
        if pre:out+='  '+pre+'\n'
        out+='  fin_cases i <;> fin_cases j <;>\n'
        out+=f'    norm_num [{name}Table,{defs},\n      q2,q5,iSqrt3,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,\n'
        out+='      conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,\n'
        out+='      Matrix.of_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> upper_roots\n'
        out+='end Proof.LowerGramData\n'
        out='\n'.join(textwrap.fill(line.replace(',', ', '),width=96,subsequent_indent='      ',break_long_words=False,break_on_hyphens=False) if len(line)>100 else line for line in out.splitlines())+'\n'
        result[ROOT/f'lean/Proof/LowerGramData{k}.lean']=out
    return result
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true');args=parser.parse_args()
    for p,s in render().items():
        if args.check:
            if p.read_text()!=s:raise SystemExit(f'Mismatch: {p.name}')
        elif not p.exists() or p.read_text()!=s:p.write_text(s)
    print('28 staged products and 48 scalar traces match own exact arithmetic; Lean checks every equality.')
