/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityModel

/-! The reference basis and its linear map into the represented projection words. -/

@[expose] public section

namespace Proof.RigidityCertificate.Representation

open Matrix RigidityWords RigidityPolynomial RigidityProjections TraceInput
open scoped Matrix.Norms.L2Operator

noncomputable def flatten : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] (Fin 9 → ℂ) where
  toFun A i := A ⟨i.val / 3, by omega⟩ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem flatten_injective : Function.Injective flatten := by
  intro A B h
  ext p q
  let i : Fin 9 := ⟨3 * p.val + q.val, by omega⟩
  have hp : (⟨i.val / 3, by omega⟩ : Fin 3) = p := by
    apply Fin.ext
    dsimp [i]
    omega
  have hq : (⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = q := by
    apply Fin.ext
    dsimp [i]
    omega
  have hh := congrFun h i
  change A ⟨i.val / 3, by omega⟩ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ =
    B ⟨i.val / 3, by omega⟩ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ at hh
  simpa only [hp, hq] using hh

noncomputable def referenceBasis : Matrix (Fin 9) (Fin 9) ℂ :=
  fun i j => flatten (eval Model.referenceLetters (word j.val)) i

theorem flatten_basis_sum (x : Fin 9 → ℂ) :
    flatten (∑ j : Fin 9, x j • eval Model.referenceLetters (word j.val)) =
      referenceBasis *ᵥ x := by
  ext i
  simp [flatten, referenceBasis, Matrix.mulVec, dotProduct, mul_comm]

def pad (x : Fin 9 → ℂ) (i : Fin 61) : ℂ :=
  Fin.addCases (m := 9) (n := 52) (motive := fun _ => ℂ) x (fun _ => 0) i

theorem reference_basis_ker_zero (x : Fin 9 → ℂ) (hx : referenceBasis *ᵥ x = 0) : x = 0 := by
  have hsum : ∑ j : Fin 9, x j • eval Model.referenceLetters (word j.val) = 0 := by
    apply flatten_injective
    rw [flatten_basis_sum, hx, map_zero]
  have hp : ∑ j : Fin 61, pad x j • eval Model.referenceLetters (word j.val) = 0 := by
    rw [Fin.sum_univ_add (a := 9) (b := 52)]
    simpa [pad] using hsum
  have hfull := Model.model_relation_of_reference (pad x) hp
  have hsmall : complexMatrix KernelData.basis *ᵥ x = 0 := by
    funext i
    have hh := congrFun hfull i
    change (∑ j : Fin 61, complexMatrix KernelData.evaluation i j * pad x j) = 0 at hh
    rw [Fin.sum_univ_add (a := 9) (b := 52)] at hh
    change (∑ j : Fin 9,
      complexMatrix KernelData.evaluation i (Fin.castAdd 52 j) * x j) = 0
    simpa [pad] using hh
  apply Matrix.mulVec_injective_of_isUnit Kernel.basis_isUnit
  simpa using hsmall

theorem reference_basis_isUnit : IsUnit referenceBasis := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  apply reference_basis_ker_zero
  rw [Matrix.mulVec_sub, hxy, sub_self]

theorem reference_words_linearIndependent :
    LinearIndependent ℂ (fun j : Fin 9 => eval Model.referenceLetters (word j.val)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro x hx i
  have hz : referenceBasis *ᵥ x = 0 := by
    rw [← flatten_basis_sum, hx, map_zero]
  exact congrFun (reference_basis_ker_zero x hz) i

noncomputable def referenceInverse : Matrix (Fin 9) (Fin 9) ℂ :=
  Classical.choose reference_basis_isUnit.exists_left_inv

theorem referenceInverse_mul : referenceInverse * referenceBasis = 1 :=
  Classical.choose_spec reference_basis_isUnit.exists_left_inv

theorem referenceBasis_mul_inverse : referenceBasis * referenceInverse = 1 := by
  exact mul_eq_one_comm.mp referenceInverse_mul

noncomputable def coordinates : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] (Fin 9 → ℂ) where
  toFun A := referenceInverse *ᵥ flatten A
  map_add' A B := by rw [map_add, Matrix.mulVec_add]
  map_smul' c A := by
    simpa only [map_smul, RingHom.id_apply] using
      Matrix.mulVec_smul referenceInverse c (flatten A)

theorem reconstruct_coordinates (A : Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ j : Fin 9, coordinates A j • eval Model.referenceLetters (word j.val) = A := by
  apply flatten_injective
  rw [flatten_basis_sum]
  change referenceBasis *ᵥ (referenceInverse *ᵥ flatten A) = flatten A
  rw [Matrix.mulVec_mulVec, referenceBasis_mul_inverse, Matrix.one_mulVec]

theorem coordinates_basis (j : Fin 9) :
    coordinates (eval Model.referenceLetters (word j.val)) = Pi.single j 1 := by
  have hc : referenceBasis *ᵥ Pi.single j (1 : ℂ) =
      flatten (eval Model.referenceLetters (word j.val)) := by
    ext i
    simp [Matrix.mulVec, dotProduct, referenceBasis, Pi.single_apply]
  change referenceInverse *ᵥ flatten (eval Model.referenceLetters (word j.val)) = Pi.single j 1
  rw [← hc, Matrix.mulVec_mulVec, referenceInverse_mul, Matrix.one_mulVec]

noncomputable def represented (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ where
  toFun A := ∑ j : Fin 9, coordinates A j • eval (letters m U) (word j.val)
  map_add' A B := by simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply]

theorem represented_basis (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (j : Fin 9) :
    represented m U (eval Model.referenceLetters (word j.val)) =
      eval (letters m U) (word j.val) := by
  simp [represented, coordinates_basis]

theorem represented_one (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) : represented m U 1 = 1 := by
  simpa [word, KernelData.words, eval] using represented_basis m U 0

theorem represented_letter (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (x : Letter) :
    represented m U (Model.referenceLetters x) = letters m U x := by
  fin_cases x
  · simpa [word, KernelData.words, eval] using represented_basis m U 1
  · simpa [word, KernelData.words, eval] using represented_basis m U 2
  · simpa [word, KernelData.words, eval] using represented_basis m U 3
  · simpa [word, KernelData.words, eval] using represented_basis m U 4

theorem combination_pad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Letter → Matrix ι ι ℂ) (x : Fin 9 → ℂ) :
    ∑ j : Fin 61, pad x j • eval X (word j.val) =
      ∑ j : Fin 9, x j • eval X (word j.val) := by
  rw [Fin.sum_univ_add (a := 9) (b := 52)]
  simp [pad]

/-- The norm bound makes the linear map agree on every stored reference word. -/
theorem represented_word (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13)
    (j : Fin 61) :
    represented m U (eval Model.referenceLetters (word j.val)) =
      eval (letters m U) (word j.val) := by
  let A := eval Model.referenceLetters (word j.val)
  let x : Fin 61 → ℂ := Pi.single j 1 - pad (coordinates A)
  have hx : ∑ i : Fin 61, x i • eval Model.referenceLetters (word i.val) = 0 := by
    dsimp [x]
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [combination_pad]
    simpa [Pi.single_apply, A] using sub_eq_zero.mpr (reconstruct_coordinates A).symm
  have ha := Model.reference_relations_vanish m hm U hU hopt x hx
  dsimp [x] at ha
  simp only [sub_smul, Finset.sum_sub_distrib] at ha
  rw [combination_pad] at ha
  have hs : (∑ i : Fin 61, (Pi.single j (1 : ℂ) : Fin 61 → ℂ) i • eval (letters m U) (word i.val)) =
      eval (letters m U) (word j.val) := by simp [Pi.single_apply]
  rw [hs] at ha
  exact (sub_eq_zero.mp ha).symm

theorem reference_letters_star (x : Letter) :
    (Model.referenceLetters x)ᴴ = Model.referenceLetters x := by
  have h0 : (diagonal ![(1 : ℂ), 0, 0])ᴴ = diagonal ![(1 : ℂ), 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  have h1 : (diagonal ![(0 : ℂ), 1, 0])ᴴ = diagonal ![(0 : ℂ), 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  fin_cases x <;> simp [Model.referenceLetters, h0, h1, Matrix.mul_assoc]

theorem reference_letters_multiply (x y : Letter) (hf : sameFamily x y) :
    Model.referenceLetters x * Model.referenceLetters y =
      if x = y then Model.referenceLetters x else 0 := by
  let P0 : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, 0, 0]
  let P1 : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![0, 1, 0]
  have h00 : P0 * P0 = P0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P0, diagonal_mul_diagonal]
  have h01 : P0 * P1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P0, P1, diagonal_mul_diagonal]
  have h10 : P1 * P0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P0, P1, diagonal_mul_diagonal]
  have h11 : P1 * P1 = P1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P1, diagonal_mul_diagonal]
  dsimp only [P0, P1] at h00 h01 h10 h11
  fin_cases x <;> fin_cases y <;> norm_num [sameFamily] at hf <;>
    simp [Model.referenceLetters, conjugate_mul refR _ _ refR_unitary, h00, h01, h10, h11]

def productIndexRows : Array (Array (Option (Fin 61))) := #[
  #[some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8],
  #[some 1, some 1, none, some 5, some 6, some 5, some 6, none, none],
  #[some 2, none, some 2, some 7, some 8, none, none, some 7, some 8],
  #[some 3, some 9, some 10, some 3, none, some 21, some 22, some 23, some 24],
  #[some 4, some 11, some 12, none, some 4, some 25, some 26, some 27, some 28],
  #[some 5, some 13, some 14, some 5, none, some 29, some 30, some 31, some 32],
  #[some 6, some 15, some 16, none, some 6, some 33, some 34, some 35, some 36],
  #[some 7, some 17, some 18, some 7, none, some 37, some 38, some 39, some 40],
  #[some 8, some 19, some 20, none, some 8, some 41, some 42, some 43, some 44]]

def productIndex (i j : Fin 9) : Option (Fin 61) :=
  (productIndexRows[i.val]!)[j.val]!

theorem productIndex_correct (i j : Fin 9) :
    normalize (word i.val ++ word j.val) = (productIndex i j).map (fun k => word k.val) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

def reverseIndex : Fin 9 → Fin 61 := ![0, 1, 2, 3, 4, 9, 11, 10, 12]

theorem reverseIndex_correct (i : Fin 9) :
    word (reverseIndex i).val = (word i.val).reverse := by
  fin_cases i <;> decide +kernel

theorem eval_basis_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Letter → Matrix ι ι ℂ)
    (hX : ∀ x y, sameFamily x y → X x * X y = if x = y then X x else 0)
    (i j : Fin 9) :
    eval X (word i.val) * eval X (word j.val) =
      match productIndex i j with | none => 0 | some k => eval X (word k.val) := by
  have h := normalize_sound X hX (word i.val ++ word j.val)
  rw [productIndex_correct, eval_append] at h
  cases hp : productIndex i j with
  | none => simpa [hp, evalOpt] using h.symm
  | some k => simpa [hp, evalOpt] using h.symm

theorem represented_mul_basis (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13)
    (i j : Fin 9) :
    represented m U (eval Model.referenceLetters (word i.val) *
      eval Model.referenceLetters (word j.val)) =
      eval (letters m U) (word i.val) * eval (letters m U) (word j.val) := by
  rw [eval_basis_product Model.referenceLetters reference_letters_multiply,
    eval_basis_product (letters m U) (letters_multiply m U hU)]
  cases hp : productIndex i j with
  | none => simp
  | some k => exact represented_word m hm U hU hopt k

theorem represented_star_basis (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13)
    (i : Fin 9) :
    represented m U (eval Model.referenceLetters (word i.val))ᴴ =
      (eval (letters m U) (word i.val))ᴴ := by
  rw [← eval_reverse Model.referenceLetters reference_letters_star,
    ← reverseIndex_correct]
  rw [represented_word m hm U hU hopt]
  rw [reverseIndex_correct, eval_reverse (letters m U) (letters_star m U)]

theorem represented_mul (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13)
    (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    represented m U (A * B) = represented m U A * represented m U B := by
  calc
    _ = represented m U ((∑ i : Fin 9, coordinates A i •
          eval Model.referenceLetters (word i.val)) *
        (∑ j : Fin 9, coordinates B j • eval Model.referenceLetters (word j.val))) := by
      rw [reconstruct_coordinates, reconstruct_coordinates]
    _ = (∑ i : Fin 9, coordinates A i • eval (letters m U) (word i.val)) *
        (∑ j : Fin 9, coordinates B j • eval (letters m U) (word j.val)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        map_sum, map_smul, smul_smul, represented_mul_basis m hm U hU hopt]
    _ = _ := rfl

theorem represented_star (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13)
    (A : Matrix (Fin 3) (Fin 3) ℂ) :
    represented m U Aᴴ = (represented m U A)ᴴ := by
  calc
    _ = represented m U (∑ i : Fin 9, star (coordinates A i) •
        (eval Model.referenceLetters (word i.val))ᴴ) := by
      congr 1
      conv_lhs => rw [← reconstruct_coordinates A]
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
    _ = ∑ i : Fin 9, star (coordinates A i) • (eval (letters m U) (word i.val))ᴴ := by
      simp only [map_sum, map_smul, represented_star_basis m hm U hU hopt]
    _ = _ := by
      change _ = (∑ i : Fin 9, coordinates A i • eval (letters m U) (word i.val))ᴴ
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]

end Proof.RigidityCertificate.Representation
