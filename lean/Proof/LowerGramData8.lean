/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerGramData7
/-! Project-computed products for the full four-input Gram; every equality is checked. -/
@[expose] public section
namespace Proof.LowerGramData
open Matrix UpperGeometry LowerStationarity
open scoped Matrix.Norms.L2Operator
noncomputable def zuTable : Matrix (Fin 4) (Fin 4) ℂ :=
  !![((-9945 / 896 : ℂ) + (-1755 / 448 : ℂ) * iSqrt3),  ((5499 / 224 : ℂ) + (117 / 112 : ℂ) *
      iSqrt3),  ((5265 / 448 : ℂ) + (-7215 / 448 : ℂ) * iSqrt3),  ((-9 / 28 : ℂ) + (9 / 112 : ℂ)
      * iSqrt3);
      ((5499 / 224 : ℂ) + (117 / 112 : ℂ) * iSqrt3),  ((-77103 / 1120 : ℂ) + (-2691 / 560 : ℂ) *
      iSqrt3),  ((-31239 / 448 : ℂ) + (-897 / 16 : ℂ) * iSqrt3),  ((909 / 1120 : ℂ) + (18 / 35 :
      ℂ) * iSqrt3);
      ((5265 / 448 : ℂ) + (-7215 / 448 : ℂ) * iSqrt3),  ((-31239 / 448 : ℂ) + (-897 / 16 : ℂ) *
      iSqrt3),  ((-67275 / 896 : ℂ) + (-49725 / 448 : ℂ) * iSqrt3),  ((837 / 448 : ℂ) + (549 /
      224 : ℂ) * iSqrt3);
      ((-9 / 28 : ℂ) + (9 / 112 : ℂ) * iSqrt3),  ((909 / 1120 : ℂ) + (18 / 35 : ℂ) * iSqrt3),
      ((837 / 448 : ℂ) + (549 / 224 : ℂ) * iSqrt3),  ((-27 / 1120 : ℂ) + (-9 / 560 : ℂ) *
      iSqrt3)]

set_option maxHeartbeats 0 in
-- Exact scalar traces of staged products, checked under the shared resource guard.
set_option maxRecDepth 10000 in
theorem zu_eq (i j : Fin 4) :
    trace (ZX i * inputN j - ZN i * inputX j + (1 / 2 : ℂ) • (ZX i * commHint j - ZC i * inputX
      j)) = zuTable i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [zuTable, ZX, ZN, ZC, inputX, inputN, commHint, rot, roots,
      RigidityCertificate.MatrixUnits.unit, Matrix.single, etaCoeff, refR_eq,
      q2,q5,iSqrt3,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,
      conjTranspose_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.of_apply,Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> upper_roots
end Proof.LowerGramData
