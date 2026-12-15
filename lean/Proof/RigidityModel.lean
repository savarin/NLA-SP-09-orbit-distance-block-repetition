/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityReference
public import Proof.RigidityOptimizerRelations

/-! The denominator-cleared rational model and the complex reference representation. -/

@[expose] public section

namespace Proof.RigidityCertificate.Model

open Matrix RigidityWords RigidityTrace RigidityPolynomial RigidityProjections TraceInput
open scoped Matrix.Norms.L2Operator

noncomputable def similarity : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal ![((Real.sqrt 5 : ℝ) : ℂ), ((Real.sqrt 2 : ℝ) : ℂ), 1]

noncomputable def referenceLetters : Letter → Matrix (Fin 3) (Fin 3) ℂ :=
  ![diagonal ![1, 0, 0], diagonal ![0, 1, 0],
    refRᴴ * diagonal ![1, 0, 0] * refR, refRᴴ * diagonal ![0, 1, 0] * refR]

noncomputable def rationalLetters (x : Letter) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 64 : ℂ) • complexMatrix (KernelData.modelLetter x)

theorem similarity_isUnit : IsUnit similarity := by
  apply Matrix.isUnit_diagonal.mpr
  apply Pi.isUnit_iff.mpr
  intro i
  fin_cases i <;> simp [isUnit_iff_ne_zero]

theorem letter_intertwine (x : Letter) :
    referenceLetters x * similarity = similarity * rationalLetters x := by
  have h2 := ofReal_sqrt_sq 2 (by norm_num)
  have h5 := ofReal_sqrt_sq 5 (by norm_num)
  push_cast at h2 h5
  have h23 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [pow_succ, h2]
  have h53 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 3 = 5 * ((Real.sqrt 5 : ℝ) : ℂ) := by
    rw [pow_succ, h5]
  fin_cases x <;>
    dsimp only [referenceLetters, rationalLetters, KernelData.modelLetter] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [similarity, refR_eq,
      KernelData.modelR, complexMatrix, embed_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp only [h2, h5, h23, h53, map_ofNat] <;>
    norm_num <;> ring_nf

theorem word_intertwine (w : Word) :
    eval referenceLetters w * similarity = similarity * eval rationalLetters w := by
  induction w with
  | nil => simp [eval]
  | cons x w ih =>
    simp only [eval, Matrix.mul_assoc, ih]
    rw [← Matrix.mul_assoc, letter_intertwine, Matrix.mul_assoc]

theorem complexMatrix_eval (X : Letter → Matrix (Fin 3) (Fin 3) Coeff) (w : Word) :
    complexMatrix (eval X w) = eval (fun x => complexMatrix (X x)) w := by
  induction w with
  | nil => simp [eval]
  | cons x w ih => simp only [eval, complexMatrix_mul, ih]

theorem eval_smul (c : ℂ) (X : Letter → Matrix (Fin 3) (Fin 3) ℂ) (w : Word) :
    eval (fun x => c • X x) w = c ^ w.length • eval X w := by
  induction w with
  | nil => simp [eval]
  | cons x w ih =>
    simp only [eval, List.length_cons, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [pow_succ]

theorem word_length_le (j : Fin 61) : (word j.val).length ≤ 4 := by
  revert j
  decide +kernel

/-- Every evaluated column has the same denominator-clearing scale, including short words. -/
theorem evaluation_intertwine (j : Fin 61) :
    similarity * complexMatrix (KernelData.modelEvaluation j) =
      (64 ^ 4 : ℂ) • (eval referenceLetters (word j.val) * similarity) := by
  have hi := word_intertwine (word j.val)
  rw [show rationalLetters = (fun x => (1 / 64 : ℂ) •
    complexMatrix (KernelData.modelLetter x)) from rfl, eval_smul,
    ← complexMatrix_eval] at hi
  change similarity * complexMatrix
    ((64 ^ (4 - (word j.val).length) : Coeff) •
      eval KernelData.modelLetter (word j.val)) = _
  rw [complexMatrix_smul, Matrix.mul_smul, hi, Matrix.mul_smul, smul_smul]
  congr 1
  have hlen := word_length_le j
  have hp : (64 : ℂ) ^ 4 = (64 : ℂ) ^ (4 - (word j.val).length) *
      (64 : ℂ) ^ (word j.val).length := by
    rw [← pow_add, Nat.sub_add_cancel hlen]
  rw [map_pow]
  simp only [map_ofNat]
  rw [hp, one_div, inv_pow]
  field_simp

/-- A relation among the actual reference matrices annihilates the stored evaluation matrix. -/
theorem model_relation_of_reference (x : Fin 61 → ℂ)
    (hx : ∑ j : Fin 61, x j • eval referenceLetters (word j.val) = 0) :
    complexMatrix KernelData.evaluation *ᵥ x = 0 := by
  let A := ∑ j : Fin 61, x j • complexMatrix (KernelData.modelEvaluation j)
  have hSA : similarity * A = 0 := by
    calc
      _ = (64 ^ 4 : ℂ) • ((∑ j : Fin 61,
          x j • eval referenceLetters (word j.val)) * similarity) := by
        simp only [A, Matrix.mul_sum, Matrix.mul_smul, evaluation_intertwine,
          Finset.sum_mul, Finset.smul_sum, Matrix.smul_mul, smul_smul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [mul_comm]
      _ = 0 := by rw [hx, Matrix.zero_mul, smul_zero]
  obtain ⟨T, hT⟩ := similarity_isUnit.exists_left_inv
  have hA : A = 0 := by
    calc
      A = 1 * A := (Matrix.one_mul _).symm
      _ = (T * similarity) * A := by rw [hT]
      _ = T * (similarity * A) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hSA, Matrix.mul_zero]
  funext i
  change (∑ j : Fin 61, embed (KernelData.evaluation i j) * x j) = 0
  let a : Fin 3 := ⟨i.val / 3, by omega⟩
  let b : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  calc
    _ = A a b := by
      simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j hj
      change embed (KernelData.modelEvaluation j a b) * x j =
        x j * embed (KernelData.modelEvaluation j a b)
      exact mul_comm _ _
    _ = 0 := congrArg (fun M => M a b) hA

/-- Every relation among the 61 stored reference words holds at an optimizer. -/
theorem reference_relations_vanish (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13)
    (x : Fin 61 → ℂ)
    (hx : ∑ i : Fin 61, x i • eval referenceLetters (word i.val) = 0) :
    ∑ i : Fin 61, x i • eval (letters m U) (word i.val) = 0 := by
  exact OptimizerRelations.all_model_relations_vanish m hm U hU hopt x
    (model_relation_of_reference x hx)

end Proof.RigidityCertificate.Model
