/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerGramTable
/-! Exact completion of the four-input Gram at the constrained spectral limits. -/
@[expose] public section
namespace Proof.LowerCompletedSquare
open Matrix LowerTangent LowerLeadingInputs LowerFamilyJets LowerWeighted
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable def parameters (Y : Fin 3 → Small 6) (T : Small 6) : Fin 4 → Small 6 :=
  ![Z Y 0,Z Y 1,Z Y 2,T]
noncomputable def squareRoot (Y : Fin 3 → Small 6) (T : Small 6) : Small 6 :=
  T + (3835 / 7 : ℂ) • Y 0 ^ 2 - (46397 / 7 : ℂ) • Y 1 ^ 2 -
    (10725 / 7 : ℂ) • Y 2 ^ 2

theorem squareRoot_star (Y : Fin 3 → Small 6) (T : Small 6)
    (hy : ∀ j, (Y j)ᴴ = Y j) (ht : Tᴴ = T) :
    (squareRoot Y T)ᴴ = squareRoot Y T := by
  simp [squareRoot,conjTranspose_add,conjTranspose_sub,conjTranspose_smul,
    conjTranspose_pow,hy,ht]

theorem square_nonneg (Y : Fin 3 → Small 6) (T : Small 6)
    (hy : ∀ j, (Y j)ᴴ = Y j) (ht : Tᴴ = T) :
    0 ≤ (trace (squareRoot Y T ^ 2)).re := by
  have hp := (posSemidef_conjTranspose_mul_self (squareRoot Y T)).trace_nonneg
  rw [squareRoot_star Y T hy ht,← pow_two] at hp
  exact (RCLike.nonneg_iff.mp hp).1

theorem trace_identity (Y : Fin 3 → Small 6) (T : Small 6) :
    (∑ i : Fin 4, ∑ j : Fin 4, LowerGramTable.G i j *
      trace (parameters Y T i * parameters Y T j)) + trace (fourth Y) =
      (kappa : ℂ) * LowerObstruction.obstruction Y +
        (1 / 52 : ℂ) * trace (squareRoot Y T ^ 2) := by
  simp only [parameters,LowerGramTable.G,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  norm_num [Z,bCoeff,fourth,Fin.sum_univ_three,trace_sum,trace_smul,
    squareRoot,LowerObstruction.obstruction,kappa,eCoeff,kDiag,pow_two,
    Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,trace_add,trace_sub]
  have hs (A B : Small 6) : trace (A * (A * (B * B))) = trace (B * (B * (A * A))) := by
    simpa only [Matrix.mul_assoc] using trace_mul_comm (A * A) (B * B)
  have ht (A : Small 6) : trace (T * (A * A)) = trace (A * (A * T)) := by
    simpa only [Matrix.mul_assoc] using trace_mul_comm T (A * A)
  simp only [Matrix.mul_assoc]
  rw [hs (Y 1) (Y 0),hs (Y 2) (Y 0),hs (Y 2) (Y 1),ht (Y 0),ht (Y 1),ht (Y 2)]
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.mul_assoc]
  ring
end Proof.LowerCompletedSquare
