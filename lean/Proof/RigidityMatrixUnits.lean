/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityRepresentation

/-! A concrete matrix-unit intertwiner for the rigidity representation. -/

@[expose] public section

namespace Proof.RigidityCertificate.MatrixUnits

open Matrix RigidityProjections
open scoped Matrix.Norms.L2Operator

noncomputable def unit (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := single i j 1

@[simp] theorem unit_mul (i j k l : Fin 3) :
    unit i j * unit k l = if j = k then unit i l else 0 := by
  by_cases h : j = k
  · subst k
    simp [unit]
  · simp [unit, h]

@[simp] theorem unit_star (i j : Fin 3) : (unit i j)ᴴ = unit j i := by
  simp [unit]

theorem unit_sum : ∑ i : Fin 3, unit i i = 1 := by
  exact sum_single_one

noncomputable def repeated (m : ℕ) :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ where
  toFun := blockRepeat m
  map_add' := blockRepeat_add m
  map_smul' c A := by simpa using blockRepeat_smul m c A

noncomputable def J (m : ℕ) (i j : Fin 3) := repeated m (unit i j)

@[simp] theorem J_mul (m : ℕ) (i j k l : Fin 3) :
    J m i j * J m k l = if j = k then J m i l else 0 := by
  change blockRepeat m (unit i j) * blockRepeat m (unit k l) = _
  rw [blockRepeat_mul, unit_mul]
  split_ifs
  · rfl
  · exact (repeated m).map_zero

@[simp] theorem J_star (m : ℕ) (i j : Fin 3) : (J m i j)ᴴ = J m j i := by
  change (blockRepeat m (unit i j))ᴴ = blockRepeat m (unit j i)
  rw [blockRepeat_conjTranspose, unit_star]

theorem J_sum (m : ℕ) : ∑ i : Fin 3, J m i i = 1 := by
  change ∑ i : Fin 3, repeated m (unit i i) = 1
  rw [← map_sum, unit_sum]
  exact blockRepeat_one m

section Intertwiner

variable (m : ℕ)
variable (φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ)
variable (hmul : ∀ A B, φ (A * B) = φ A * φ B)
variable (hstar : ∀ A, φ Aᴴ = (φ A)ᴴ)
variable (hdiag : ∀ i, φ (unit i i) = J m i i)

include hmul in
theorem image_mul (i j k l : Fin 3) :
    φ (unit i j) * φ (unit k l) = if j = k then φ (unit i l) else 0 := by
  rw [← hmul, unit_mul]
  split_ifs <;> simp

include hstar in
theorem image_star (i j : Fin 3) : (φ (unit i j))ᴴ = φ (unit j i) := by
  rw [← hstar, unit_star]

noncomputable def intertwiner := ∑ i : Fin 3, φ (unit i 0) * J m 0 i

include hmul hstar hdiag in
theorem intertwiner_unitary : (intertwiner m φ)ᴴ * intertwiner m φ = 1 := by
  have ht (i j : Fin 3) :
      (J m i 0 * φ (unit 0 i)) * (φ (unit j 0) * J m 0 j) =
        if i = j then J m i i else 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (φ (unit 0 i)), image_mul m φ hmul]
    split_ifs with h
    · subst j
      rw [hdiag]
      simp
    · simp
  simp only [intertwiner, conjTranspose_sum, conjTranspose_mul, J_star, image_star m φ hstar,
    Finset.sum_mul, Finset.mul_sum, ht]
  simpa using J_sum m

include hmul in
theorem intertwiner_unit (a b : Fin 3) :
    intertwiner m φ * J m a b = φ (unit a b) * intertwiner m φ := by
  have hl (i : Fin 3) : (φ (unit i 0) * J m 0 i) * J m a b =
      if i = a then φ (unit a 0) * J m 0 b else 0 := by
    rw [Matrix.mul_assoc, J_mul]
    split_ifs with h
    · subst i; rfl
    · simp
  have hr (i : Fin 3) : φ (unit a b) * (φ (unit i 0) * J m 0 i) =
      if b = i then φ (unit a 0) * J m 0 i else 0 := by
    rw [← Matrix.mul_assoc, image_mul m φ hmul]
    split_ifs <;> simp
  simp only [intertwiner, Finset.sum_mul, Finset.mul_sum, hl, hr]
  simp

theorem matrix_sum_units (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A = ∑ i : Fin 3, ∑ j : Fin 3, A i j • unit i j := by
  simpa only [unit, smul_single, smul_eq_mul, mul_one] using matrix_eq_sum_single A

include hmul in
theorem intertwiner_matrix (A : Matrix (Fin 3) (Fin 3) ℂ) :
    intertwiner m φ * repeated m A = φ A * intertwiner m φ := by
  conv_lhs => rw [matrix_sum_units A]
  conv_rhs => rw [matrix_sum_units A]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  change (∑ i : Fin 3, ∑ j : Fin 3, A i j • (intertwiner m φ * J m i j)) = _
  simp_rw [intertwiner_unit m φ hmul]

include hmul hstar hdiag in
theorem represented_conjugation (A : Matrix (Fin 3) (Fin 3) ℂ) :
    φ A = intertwiner m φ * blockRepeat m A * (intertwiner m φ)ᴴ := by
  have hV := intertwiner_unitary m φ hmul hstar hdiag
  calc
    φ A = (φ A * intertwiner m φ) * (intertwiner m φ)ᴴ := by
      rw [Matrix.mul_assoc, unitary_other_side _ hV, Matrix.mul_one]
    _ = _ := by rw [← intertwiner_matrix m φ hmul]; rfl

end Intertwiner

theorem J_eq_projection (m : ℕ) (i : Fin 3) : J m i i = spectralProjection m i := by
  ext ⟨a, p⟩ ⟨b, q⟩
  by_cases hab : a = b <;> by_cases hp : p = i <;> by_cases hq : q = i <;>
    simp_all [J, repeated, blockRepeat, unit, Matrix.single, spectralProjection,
      diagonal_apply, eq_comm]

section BlockDiagonal

variable (m : ℕ)
variable (φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ)
variable (hmul : ∀ A B, φ (A * B) = φ A * φ B)
variable (hdiag : ∀ i, φ (unit i i) = J m i i)

include hmul hdiag in
theorem intertwiner_block_diagonal (p q : Fin m × Fin 3) (hpq : p.2 ≠ q.2) :
    intertwiner m φ p q = 0 := by
  have h := intertwiner_unit m φ hmul p.2 p.2
  rw [hdiag, J_eq_projection] at h
  have he := congrArg (fun M => M p q) h
  simpa [spectralProjection, mul_diagonal, diagonal_mul, hpq, Ne.symm hpq] using he.symm

end BlockDiagonal

theorem unit_diagonal_zero : unit 0 0 = Model.referenceLetters 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unit, Matrix.single, Model.referenceLetters]

theorem unit_diagonal_one : unit 1 1 = Model.referenceLetters 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unit, Matrix.single, Model.referenceLetters]

theorem unit_diagonal_two : unit 2 2 = 1 - unit 0 0 - unit 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [unit, Matrix.single, Matrix.one_apply]

theorem represented_diagonal (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (i : Fin 3) :
    Representation.represented m U (unit i i) = J m i i := by
  have h0 : Representation.represented m U (unit 0 0) = J m 0 0 := by
    rw [unit_diagonal_zero, Representation.represented_letter, J_eq_projection]
    rfl
  have h1 : Representation.represented m U (unit 1 1) = J m 1 1 := by
    rw [unit_diagonal_one, Representation.represented_letter, J_eq_projection]
    rfl
  fin_cases i
  · exact h0
  · exact h1
  · change Representation.represented m U (unit 2 2) = J m 2 2
    rw [unit_diagonal_two, map_sub, map_sub, Representation.represented_one, h0, h1]
    change 1 - blockRepeat m (unit 0 0) - blockRepeat m (unit 1 1) =
      blockRepeat m (unit 2 2)
    rw [unit_diagonal_two, blockRepeat_sub, blockRepeat_sub, blockRepeat_one]


theorem J_diagonal_two (m : ℕ) : J m 2 2 = 1 - J m 0 0 - J m 1 1 := by
  change blockRepeat m (unit 2 2) = _
  rw [unit_diagonal_two, blockRepeat_sub, blockRepeat_sub, blockRepeat_one]
  rfl

theorem represented_conjugated_diagonal (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1) (i : Fin 3) :
    Representation.represented m U (refRᴴ * unit i i * refR) = Uᴴ * J m i i * U := by
  have h0 : Representation.represented m U (refRᴴ * unit 0 0 * refR) = Uᴴ * J m 0 0 * U := by
    have h := Representation.represented_letter m U 2
    rw [unit_diagonal_zero, J_eq_projection]
    simpa [Model.referenceLetters, letters] using h
  have h1 : Representation.represented m U (refRᴴ * unit 1 1 * refR) = Uᴴ * J m 1 1 * U := by
    have h := Representation.represented_letter m U 3
    rw [unit_diagonal_one, J_eq_projection]
    simpa [Model.referenceLetters, letters] using h
  fin_cases i
  · exact h0
  · exact h1
  · change Representation.represented m U (refRᴴ * unit 2 2 * refR) = Uᴴ * J m 2 2 * U
    rw [unit_diagonal_two, J_diagonal_two]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, refR_unitary,
      map_sub, Representation.represented_one, h0, h1, hU]

theorem classification_positive (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13) :
    ∃ T W : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ, Tᴴ * T = 1 ∧ Wᴴ * W = 1 ∧
      (∀ p q : Fin m × Fin 3, p.2 ≠ q.2 → T p q = 0) ∧
      (∀ p q : Fin m × Fin 3, p.2 ≠ q.2 → W p q = 0) ∧
      U = T * blockRepeat m refR * W := by
  let φ := Representation.represented m U
  let V := intertwiner m φ
  let R := blockRepeat m refR
  let T := U * V * Rᴴ
  have hmul : ∀ A B, φ (A * B) = φ A * φ B :=
    Representation.represented_mul m hm U hU hopt
  have hstar : ∀ A, φ Aᴴ = (φ A)ᴴ := Representation.represented_star m hm U hU hopt
  have hdiag : ∀ i, φ (unit i i) = J m i i := represented_diagonal m U
  have hV : Vᴴ * V = 1 := intertwiner_unitary m φ hmul hstar hdiag
  have hR : Rᴴ * R = 1 := by
    dsimp [R]
    rw [blockRepeat_conjTranspose, blockRepeat_mul, refR_unitary, blockRepeat_one]
  have hT : Tᴴ * T = 1 := by
    dsimp [T]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul,
      ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, unitary_other_side R hR]
  have hcomm (i : Fin 3) : T * J m i i = J m i i * T := by
    have h := intertwiner_matrix m φ hmul (refRᴴ * unit i i * refR)
    change V * blockRepeat m (refRᴴ * unit i i * refR) = _ at h
    rw [← blockRepeat_mul, ← blockRepeat_mul, ← blockRepeat_conjTranspose] at h
    change V * (Rᴴ * J m i i * R) = φ (refRᴴ * unit i i * refR) * V at h
    rw [show φ (refRᴴ * unit i i * refR) = Uᴴ * J m i i * U from
      represented_conjugated_diagonal m U hU i] at h
    have he := congrArg (fun M => U * M * Rᴴ) h
    simp only [Matrix.mul_assoc] at he
    rw [unitary_other_side R hR, Matrix.mul_one,
      ← Matrix.mul_assoc U Uᴴ, unitary_other_side U hU, Matrix.one_mul] at he
    simpa only [T, Matrix.mul_assoc] using he
  refine ⟨T, Vᴴ, hT, ?_, ?_, ?_, ?_⟩
  · simpa using unitary_other_side V hV
  · intro p q hpq
    have he := congrArg (fun M => M p q) (hcomm p.2)
    rw [J_eq_projection] at he
    simpa [spectralProjection, mul_diagonal, diagonal_mul, hpq, Ne.symm hpq] using he.symm
  · intro p q hpq
    have hz := intertwiner_block_diagonal m φ hmul hdiag q p (Ne.symm hpq)
    simp [V, conjTranspose_apply, hz]
  · dsimp [T]
    change U = (U * V * Rᴴ) * R * Vᴴ
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᴴ R, hR, Matrix.one_mul,
      unitary_other_side V hV, Matrix.mul_one]

end Proof.RigidityCertificate.MatrixUnits
