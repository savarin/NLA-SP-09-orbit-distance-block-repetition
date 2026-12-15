/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityKernelData
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityGram2

/-! Exact degree-four relation kernel, with explicit inverse and spanning witnesses. -/

set_option maxRecDepth 100000

@[expose] public section

namespace Proof.RigidityCertificate.Kernel

open Matrix KernelData

private theorem annihilation_row_0 :
    ∀ j : Fin 52, (evaluation * relations) 0 j =
      0 := by
  decide +kernel

private theorem annihilation_row_1 :
    ∀ j : Fin 52, (evaluation * relations) 1 j =
      0 := by
  decide +kernel

private theorem annihilation_row_2 :
    ∀ j : Fin 52, (evaluation * relations) 2 j =
      0 := by
  decide +kernel

private theorem annihilation_row_3 :
    ∀ j : Fin 52, (evaluation * relations) 3 j =
      0 := by
  decide +kernel

private theorem annihilation_row_4 :
    ∀ j : Fin 52, (evaluation * relations) 4 j =
      0 := by
  decide +kernel

private theorem annihilation_row_5 :
    ∀ j : Fin 52, (evaluation * relations) 5 j =
      0 := by
  decide +kernel

private theorem annihilation_row_6 :
    ∀ j : Fin 52, (evaluation * relations) 6 j =
      0 := by
  decide +kernel

private theorem annihilation_row_7 :
    ∀ j : Fin 52, (evaluation * relations) 7 j =
      0 := by
  decide +kernel

private theorem annihilation_row_8 :
    ∀ j : Fin 52, (evaluation * relations) 8 j =
      0 := by
  decide +kernel

theorem annihilation_eq :
    (evaluation * relations) =
      0 := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact annihilation_row_0 j
  · exact annihilation_row_1 j
  · exact annihilation_row_2 j
  · exact annihilation_row_3 j
  · exact annihilation_row_4 j
  · exact annihilation_row_5 j
  · exact annihilation_row_6 j
  · exact annihilation_row_7 j
  · exact annihilation_row_8 j

private theorem inverse_row_0 :
    ∀ j : Fin 9, (inverseNumerator * basis) 0 j =
      ((inverseScale : Coeff) • (1 : Matrix (Fin 9) (Fin 9) Coeff)) 0 j := by
  decide +kernel

private theorem inverse_row_1 :
    ∀ j : Fin 9, (inverseNumerator * basis) 1 j =
      ((inverseScale : Coeff) • (1 : Matrix (Fin 9) (Fin 9) Coeff)) 1 j := by
  decide +kernel

private theorem inverse_row_2 :
    ∀ j : Fin 9, (inverseNumerator * basis) 2 j =
      ((inverseScale : Coeff) • (1 : Matrix (Fin 9) (Fin 9) Coeff)) 2 j := by
  decide +kernel

private theorem inverse_row_3 :
    ∀ j : Fin 9, (inverseNumerator * basis) 3 j =
      ((inverseScale : Coeff) • (1 : Matrix (Fin 9) (Fin 9) Coeff)) 3 j := by
  decide +kernel

private theorem inverse_row_4 :
    ∀ j : Fin 9, (inverseNumerator * basis) 4 j =
      ((inverseScale : Coeff) • (1 : Matrix (Fin 9) (Fin 9) Coeff)) 4 j := by
  decide +kernel

private theorem inverse_row_5 :
    ∀ j : Fin 9, (inverseNumerator * basis) 5 j =
      ((inverseScale : Coeff) • (1 : Matrix (Fin 9) (Fin 9) Coeff)) 5 j := by
  decide +kernel

private theorem inverse_row_6 :
    ∀ j : Fin 9, (inverseNumerator * basis) 6 j =
      ((inverseScale : Coeff) • (1 : Matrix (Fin 9) (Fin 9) Coeff)) 6 j := by
  decide +kernel

private theorem inverse_row_7 :
    ∀ j : Fin 9, (inverseNumerator * basis) 7 j =
      ((inverseScale : Coeff) • (1 : Matrix (Fin 9) (Fin 9) Coeff)) 7 j := by
  decide +kernel

private theorem inverse_row_8 :
    ∀ j : Fin 9, (inverseNumerator * basis) 8 j =
      ((inverseScale : Coeff) • (1 : Matrix (Fin 9) (Fin 9) Coeff)) 8 j := by
  decide +kernel

theorem inverse_eq :
    (inverseNumerator * basis) =
      ((inverseScale : Coeff) • (1 : Matrix (Fin 9) (Fin 9) Coeff)) := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact inverse_row_0 j
  · exact inverse_row_1 j
  · exact inverse_row_2 j
  · exact inverse_row_3 j
  · exact inverse_row_4 j
  · exact inverse_row_5 j
  · exact inverse_row_6 j
  · exact inverse_row_7 j
  · exact inverse_row_8 j

theorem relations_tail : ∀ i j : Fin 52,
    relations (Fin.natAdd 9 i) j = if i = j then (relationScale : Coeff) else 0 := by
  intro i
  fin_cases i <;> decide +kernel

theorem relationScale_ne_zero : relationScale ≠ 0 := by decide +kernel

theorem inverseScale_ne_zero : inverseScale ≠ 0 := by decide +kernel

theorem basis_isUnit : IsUnit (complexMatrix basis) := by
  have h := congrArg complexMatrix inverse_eq
  rw [complexMatrix_mul, complexMatrix_smul, complexMatrix_one, map_intCast] at h
  have hd : (inverseScale : ℂ) ≠ 0 := by exact_mod_cast inverseScale_ne_zero
  have hh : ((inverseScale : ℂ)⁻¹ • complexMatrix inverseNumerator) * complexMatrix basis = 1 := by
    rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ hd, one_smul]
  exact IsUnit.of_mul_eq_one_right _ hh

set_option maxHeartbeats 2000000 in
-- Converting the explicit evaluation and its submatrix needs a larger elaboration budget.
/-- Every degree-four model relation is a combination of the certificate's 52 columns.
The larger elaboration budget handles conversion of the explicit model evaluation. -/
theorem relations_span (x : Fin 61 → ℂ) (hx : complexMatrix evaluation *ᵥ x = 0) :
    ∃ c : Fin 52 → ℂ, complexMatrix relations *ᵥ c = x := by
  have hEK : complexMatrix evaluation * complexMatrix relations = 0 := by
    rw [← complexMatrix_mul, annihilation_eq, complexMatrix_zero]
  have hK : ∀ i j : Fin 52, complexMatrix relations (Fin.natAdd 9 i) j =
      if i = j then (relationScale : ℂ) else 0 := by
    intro i j
    change embed (relations (Fin.natAdd 9 i) j) = _
    rw [relations_tail]
    split_ifs <;> simp [map_intCast]
  have heq : (complexMatrix evaluation).submatrix id (Fin.castAdd 52) =
      complexMatrix basis := rfl
  have hE : IsUnit ((complexMatrix evaluation).submatrix id (Fin.castAdd 52)) := by
    rw [heq]
    exact basis_isUnit
  exact kernel_spanned_by_relations (r := 9) (s := 52)
    (complexMatrix evaluation) (complexMatrix relations) (relationScale : ℂ)
    (by exact_mod_cast relationScale_ne_zero) hEK hK hE x hx

end Proof.RigidityCertificate.Kernel
