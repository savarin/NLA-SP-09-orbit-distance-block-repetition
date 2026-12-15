/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerCompletedSquare
/-! Positivity of the full constrained fourth-order coefficient. -/
@[expose] public section
namespace Proof.LowerGramPositive
open Matrix LowerTangent LowerLeadingInputs LowerFamilyJets LowerWeighted LowerHomogeneous
open LowerGramLift LowerGramTable LowerCompletedSquare UpperGeometry
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem parameters_star (Y : Fin 3 → Small 6) (T : Small 6)
    (hy : ∀ j, (Y j)ᴴ = Y j) (ht : Tᴴ = T) (i : Fin 4) :
    (parameters Y T i)ᴴ = parameters Y T i := by
  fin_cases i <;> dsimp only [parameters,Matrix.cons_val_zero,Matrix.cons_val_succ]
  · exact Z_star Y hy 0
  · exact Z_star Y hy 1
  · exact Z_star Y hy 2
  · exact ht

theorem X_eq (Y : Fin 3 → Small 6) (T : Small 6) :
    sums inputX (parameters Y T) = lift 6 (inputX 3) T + leading Y := by
  simp only [sums,parameters,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero,leading]
  change lift 6 (inputX 0) (Z Y 0) + (lift 6 (inputX 1) (Z Y 1) +
    (lift 6 (inputX 2) (Z Y 2) + lift 6 (inputX 3) T)) =
      lift 6 (inputX 3) T + (lift 6 (inputX 0) (Z Y 0) +
        (lift 6 (inputX 1) (Z Y 1) + lift 6 (inputX 2) (Z Y 2)))
  abel

theorem L_eq (Y : Fin 3 → Small 6) (T : Small 6) :
    sums inputL (parameters Y T) = Lk 0 Y := by
  rw [L_leading]
  simp only [sums,parameters,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  change lift 6 (inputL 0) (Z Y 0) + (lift 6 (inputL 1) (Z Y 1) +
    (lift 6 (inputL 2) (Z Y 2) + lift 6 (inputL 3) T)) =
      lift 6 (inputL 0) (Z Y 0) + (lift 6 (inputL 1) (Z Y 1) + lift 6 (inputL 2) (Z Y 2))
  have hz : lift 6 (inputL 3) T = 0 := by ext p q; simp [inputL,lift_apply]
  rw [hz]
  abel

theorem N_eq (Y : Fin 3 → Small 6) (T : Small 6) :
    sums inputN (parameters Y T) = Nk 0 Y := by
  rw [N_leading]
  simp only [sums,parameters,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,add_zero]
  change lift 6 (inputN 0) (Z Y 0) + (lift 6 (inputN 1) (Z Y 1) +
    (lift 6 (inputN 2) (Z Y 2) + lift 6 (inputN 3) T)) =
      lift 6 (inputN 0) (Z Y 0) + (lift 6 (inputN 1) (Z Y 1) + lift 6 (inputN 2) (Z Y 2))
  have hz : lift 6 (inputN 3) T = 0 := by ext p q; simp [inputN,lift_apply]
  rw [hz]
  abel

theorem full_trace (Y : Fin 3 → Small 6) (T : Small 6)
    (hy : ∀ j, (Y j)ᴴ = Y j) (ht : Tᴴ = T) :
    trace (blockRepeat 6 rho * form (lift 6 (inputX 3) T + leading Y) (Lk 0 Y) (Nk 0 Y)) =
      ∑ i : Fin 4, ∑ j : Fin 4, G i j * trace (parameters Y T i * parameters Y T j) := by
  rw [← X_eq Y T,← L_eq Y T,← N_eq Y T,form,first_eq,second_eq,
    expansion _ (parameters_star Y T hy ht),symmetrize]

theorem positive (Y : Fin 3 → Small 6) (T : Small 6)
    (hy : ∀ j, Y j ∈ LowerFamilies.orbit j) (ht : Tᴴ = T)
    (hsum : ∑ j : Fin 3, Y j = 0) :
    0 < psi (form (lift 6 (inputX 3) T + leading Y) (Lk 0 Y) (Nk 0 Y)) +
      (trace (fourth Y)).re := by
  have hh (j : Fin 3) := LowerFamilies.orbit_hermitian j _ (hy j)
  have hf := full_trace Y T hh ht
  have he := trace_identity Y T
  rw [← hf] at he
  have hr := congrArg Complex.re he
  have hs := square_nonneg Y T hh ht
  have hp := LowerObstruction.matching_obstruction_pos Y hy
    (by simpa only [Fin.sum_univ_three] using hsum)
  have hk : 0 < (kappa : ℝ) := by norm_num [kappa]
  change (trace (blockRepeat 6 rho * form (lift 6 (inputX 3) T + leading Y)
    (Lk 0 Y) (Nk 0 Y))).re + (trace (fourth Y)).re > 0
  norm_num [Complex.add_re,Complex.mul_re] at hr
  rw [hr]
  exact add_pos_of_pos_of_nonneg (mul_pos hk hp) (mul_nonneg (by norm_num) hs)
end Proof.LowerGramPositive
