/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.TraceObstruction

/-!
# Sound arithmetic for the rigidity certificate

This file contains no certificate data. Integer pairs are interpreted in the ring
`Zsqrtd (-3)`, embedded into the complex numbers by `s ↦ i √3`.
Strict row dominance of a Hermitian complex matrix proves positive definiteness.
-/

@[expose] public section

namespace Proof.RigidityCertificate

open Matrix
open scoped ComplexOrder

abbrev Coeff := Zsqrtd (-3)

/-- The intended complex embedding of the certificate's exact coefficient ring. -/
noncomputable def embed : Coeff →+* ℂ :=
  Zsqrtd.lift ⟨Complex.I * (Real.sqrt 3 : ℂ), by
    have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc
      (Complex.I * (Real.sqrt 3 : ℂ)) * (Complex.I * (Real.sqrt 3 : ℂ)) =
          Complex.I ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 := by ring
      _ = (-3 : ℤ) := by rw [Complex.I_sq, hs]; norm_num⟩

theorem embed_apply (z : Coeff) :
    embed z = (z.re : ℂ) + (z.im : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ)) := rfl

/-- Conjugation of integer pairs agrees with complex conjugation. -/
theorem embed_star (z : Coeff) : embed (star z) = star (embed z) := by
  simp [embed_apply, Complex.conj_ofReal]

/-- A coarse integer bound, chosen so every positivity check uses integers only. -/
theorem norm_embed_le (z : Coeff) : ‖embed z‖ ≤ (|z.re| + 2 * |z.im| : ℤ) := by
  have hs : ‖Complex.I * (Real.sqrt 3 : ℂ)‖ ≤ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  calc
    ‖embed z‖ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * (Complex.I * (Real.sqrt 3 : ℂ))‖ :=
      norm_add_le _ _
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ)‖ * 2 := by rw [norm_mul]; gcongr
    _ = (|z.re| + 2 * |z.im| : ℤ) := by push_cast; simp [mul_comm]

/-- Gershgorin's theorem with positive real diagonal entries proves strict positivity. -/
theorem posDef_of_row_dominance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < (A i i).re) : A.PosDef := by
  rw [hA.posDef_iff_eigenvalues_pos]
  intro i
  have hs := hA.eigenvalues_mem_spectrum_real i
  have hs' : (hA.eigenvalues i : ℂ) ∈ spectrum ℂ A := spectrum.algebraMap_mem ℂ hs
  have hs'' : (hA.eigenvalues i : ℂ) ∈ spectrum ℂ (Matrix.toLin' A) := by
    change (hA.eigenvalues i : ℂ) ∈ spectrum ℂ (Matrix.toLinAlgEquiv' A)
    rwa [AlgEquiv.spectrum_eq]
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball
    (Module.End.HasEigenvalue.of_mem_spectrum hs'')
  rw [mem_closedBall_iff_norm'] at hk
  have hre := (Complex.re_le_norm (A k k - (hA.eigenvalues i : ℂ))).trans hk
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  linarith [hrow k]

/-- Interpret every entry of an exact matrix in `ℂ`. -/
noncomputable def complexMatrix {ι κ : Type*} (A : Matrix ι κ Coeff) : Matrix ι κ ℂ :=
  A.map embed

@[simp] theorem complexMatrix_zero {ι κ : Type*} :
    complexMatrix (0 : Matrix ι κ Coeff) = 0 := by
  ext i j
  simp [complexMatrix]

@[simp] theorem complexMatrix_one {ι : Type*} [DecidableEq ι] :
    complexMatrix (1 : Matrix ι ι Coeff) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [complexMatrix, Matrix.one_apply, h]

theorem complexMatrix_smul {ι κ : Type*} (c : Coeff) (A : Matrix ι κ Coeff) :
    complexMatrix (c • A) = embed c • complexMatrix A := by
  ext i j
  simp [complexMatrix]

theorem complexMatrix_conjTranspose {ι κ : Type*} (A : Matrix ι κ Coeff) :
    complexMatrix Aᴴ = (complexMatrix A)ᴴ := by
  ext i j
  exact embed_star _

theorem complexMatrix_mul {ι κ η : Type*} [Fintype κ]
    (A : Matrix ι κ Coeff) (B : Matrix κ η Coeff) :
    complexMatrix (A * B) = complexMatrix A * complexMatrix B := by
  ext i j
  simp [complexMatrix, Matrix.mul_apply, map_sum, map_mul]

/-- Soundness of the certificate's integer-only row tests. -/
theorem posDef_of_integer_dominance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Coeff) (hA : A.IsHermitian)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i,
      (|(A i j).re| + 2 * |(A i j).im|) < (A i i).re) : (complexMatrix A).PosDef := by
  apply posDef_of_row_dominance
  · rw [Matrix.IsHermitian, ← complexMatrix_conjTranspose, hA.eq]
  · intro i
    calc
      ∑ j ∈ Finset.univ.erase i, ‖complexMatrix A i j‖
          ≤ ∑ j ∈ Finset.univ.erase i,
              ((|(A i j).re| + 2 * |(A i j).im| : ℤ) : ℝ) :=
        Finset.sum_le_sum fun j _ => norm_embed_le (A i j)
      _ < ((A i i).re : ℝ) := by exact_mod_cast hrow i
      _ = (complexMatrix A i i).re := by simp [complexMatrix, embed_apply]

/-- A positive definite square congruence forces the original matrix positive definite.
No inverse or rank witness for the congruence matrix has to be supplied in the certificate. -/
theorem posDef_of_congruence {ι : Type*} [Fintype ι]
    (Z S : Matrix ι ι ℂ) (h : (Sᴴ * Z * S).PosDef) : Z.PosDef := by
  classical
  have hu : IsUnit S := by
    have hd := h.isUnit
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul] at hd
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_of_mul_isUnit_right hd
  exact hu.posDef_star_left_conjugate_iff.mp h

/-- A relation matrix with an invertible lower block spans the full evaluation kernel.
This is the exact elimination argument behind the certificate's dimension count. -/
theorem kernel_spanned_by_relations {𝕜 : Type*} [Field 𝕜] {r s : ℕ}
    (E : Matrix (Fin r) (Fin (r + s)) 𝕜) (K : Matrix (Fin (r + s)) (Fin s) 𝕜)
    (d : 𝕜) (hd : d ≠ 0) (hEK : E * K = 0)
    (hK : ∀ i j, K (Fin.natAdd r i) j = if i = j then d else 0)
    (hE : IsUnit (E.submatrix id (Fin.castAdd s)))
    (x : Fin (r + s) → 𝕜) (hx : E *ᵥ x = 0) : ∃ c, K *ᵥ c = x := by
  let c : Fin s → 𝕜 := fun j => x (Fin.natAdd r j) / d
  let y := x - K *ᵥ c
  have htail : ∀ i, y (Fin.natAdd r i) = 0 := by
    intro i
    simp [y, Matrix.mulVec, dotProduct, hK, c]
    field_simp
    ring
  have hEy : E *ᵥ y = 0 := by
    simp [y, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hEK, hx]
  have hhead : (E.submatrix id (Fin.castAdd s)) *ᵥ (fun i => y (Fin.castAdd s i)) = 0 := by
    ext i
    have hi := congrFun hEy i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_add, htail] using hi
  have hh : (fun i => y (Fin.castAdd s i)) = 0 := by
    apply Matrix.mulVec_injective_of_isUnit hE
    simpa using hhead
  have hy : y = 0 := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      exact congrFun hh j
    · exact htail
  refine ⟨c, ?_⟩
  exact (sub_eq_zero.mp hy).symm

end Proof.RigidityCertificate
