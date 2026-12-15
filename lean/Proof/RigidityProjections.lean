/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Proof.RigidityCertificate
public import Proof.RigidityWords
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityTraceIdentity

/-!
# Projection representation of the reference orbit-distance problem

The trace certificate uses two pairs of orthogonal projections, each of normalized trace 1/3.
For the amplified reference pair these are its spectral projections and their conjugates.
This file makes that interpretation explicit, keeping it independent of the certificate data.
-/

@[expose] public section

namespace Proof.RigidityProjections

open Matrix RigidityCertificate RigidityWords

noncomputable def spectralProjection (m : ℕ) (i : Fin 3) :
    Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ :=
  diagonal fun p => if p.2 = i then 1 else 0

theorem spectralProjection_mul (m : ℕ) (i j : Fin 3) :
    spectralProjection m i * spectralProjection m j =
      if i = j then spectralProjection m i else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [ite_true, spectralProjection, diagonal_mul_diagonal]
    congr 1
    funext p
    by_cases hp : p.2 = i <;> simp [hp]
  · rw [ite_eq_right hij]
    rw [spectralProjection, spectralProjection, diagonal_mul_diagonal]
    have h : (fun p : Fin m × Fin 3 =>
        (if p.2 = i then (1 : ℂ) else 0) * (if p.2 = j then 1 else 0)) = 0 := by
      funext p
      by_cases hp : p.2 = i
      · have hq : p.2 ≠ j := by intro hh; exact hij (hp.symm.trans hh)
        simp [hp, hij]
      · simp [hp]
    rw [h]
    ext p q
    simp

theorem spectralProjection_star (m : ℕ) (i : Fin 3) :
    (spectralProjection m i)ᴴ = spectralProjection m i := by
  ext p q
  by_cases h : p = q
  · subst q
    by_cases hi : p.2 = i <;> simp [spectralProjection, conjTranspose_apply, hi]
  · simp [spectralProjection, conjTranspose_apply, h, Ne.symm h]

theorem spectralProjection_trace (m : ℕ) (i : Fin 3) :
    (spectralProjection m i).trace = (m : ℂ) := by
  rw [spectralProjection, Matrix.trace_diagonal, Fintype.sum_prod_type]
  simp

noncomputable def letters (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) :
    Letter → Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ :=
  ![spectralProjection m 0, spectralProjection m 1,
    Uᴴ * spectralProjection m 0 * U, Uᴴ * spectralProjection m 1 * U]

/-- Square isometries are also coisometries. -/
theorem unitary_other_side {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) : U * Uᴴ = 1 := by
  exact mul_eq_one_comm.mp hU

theorem conjugate_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U P Q : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    (Uᴴ * P * U) * (Uᴴ * Q * U) = Uᴴ * (P * Q) * U := by
  have hUU := unitary_other_side U hU
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul]

theorem letters_multiply (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1) :
    ∀ x y, sameFamily x y → letters m U x * letters m U y =
      if x = y then letters m U x else 0 := by
  intro x y hf
  fin_cases x <;> fin_cases y <;> norm_num [sameFamily] at hf <;>
    simp [letters, conjugate_mul U _ _ hU, spectralProjection_mul]

theorem letters_star (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (x : Letter) :
    (letters m U x)ᴴ = letters m U x := by
  fin_cases x <;> simp [letters, spectralProjection_star, Matrix.mul_assoc]

/-- The normalized matrix trace. -/
noncomputable def normalizedTrace (m : ℕ)
    (A : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) : ℂ :=
  (3 * (m : ℂ))⁻¹ * A.trace

theorem normalizedTrace_zero (m : ℕ) : normalizedTrace m 0 = 0 := by
  simp [normalizedTrace]

theorem normalizedTrace_one (m : ℕ) (hm : 0 < m) : normalizedTrace m 1 = 1 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [normalizedTrace, trace_one, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem normalizedTrace_mul_comm (m : ℕ)
    (A B : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) :
    normalizedTrace m (A * B) = normalizedTrace m (B * A) := by
  rw [normalizedTrace, normalizedTrace, Matrix.trace_mul_comm]

theorem normalizedTrace_add (m : ℕ)
    (A B : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) :
    normalizedTrace m (A + B) = normalizedTrace m A + normalizedTrace m B := by
  simp [normalizedTrace, Matrix.trace_add, mul_add]

theorem normalizedTrace_smul (m : ℕ) (c : ℂ)
    (A : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) :
    normalizedTrace m (c • A) = c * normalizedTrace m A := by
  simp only [normalizedTrace, Matrix.trace_smul, smul_eq_mul]
  ring

theorem normalizedTrace_letters (m : ℕ) (hm : 0 < m)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1) (x : Letter) :
    normalizedTrace m (letters m U x) = 1 / 3 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hconj : ∀ i, (Uᴴ * spectralProjection m i * U).trace = (m : ℂ) := by
    intro i
    rw [Matrix.trace_mul_cycle, unitary_other_side U hU, Matrix.one_mul,
      spectralProjection_trace]
  fin_cases x <;> simp [normalizedTrace, letters, hconj, spectralProjection_trace] <;> field_simp

/-- The polynomial `13 D` used by the integer trace identity. -/
noncomputable def referenceNumerator (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) :
    Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ :=
  embed ⟨-2, 4⟩ • 1 + embed ⟨14, -2⟩ • (letters m U 0 + letters m U 2) +
    embed ⟨5, 3⟩ • (letters m U 1 + letters m U 3)

/-- The spectral decomposition, with the denominator 13 cleared. -/
theorem reference_diagonal_affine (m : ℕ) :
    (13 : ℂ) • blockRepeat m refA = embed ⟨-1, 2⟩ • 1 +
      embed ⟨14, -2⟩ • spectralProjection m 0 + embed ⟨5, 3⟩ • spectralProjection m 1 := by
  apply Matrix.ext
  intro ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst b
    fin_cases i <;> fin_cases j <;>
      simp [blockRepeat, refA, centre, iSqrt3, spectralProjection, embed_apply,
        Matrix.diagonal_apply] <;> ring
  · simp [blockRepeat, spectralProjection, hab, Prod.mk.injEq]

theorem referenceNumerator_eq (m : ℕ)
    (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ) (hU : Uᴴ * U = 1) :
    referenceNumerator m U =
      (13 : ℂ) • (blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U) := by
  have hn : blockRepeat m (-refA) = -blockRepeat m refA := by
    ext p q
    by_cases h : p.1 = q.1 <;> simp [blockRepeat, h]
  rw [hn, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add, smul_add]
  have hs : (13 : ℂ) • (Uᴴ * blockRepeat m refA * U) =
      Uᴴ * ((13 : ℂ) • blockRepeat m refA) * U := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hs, reference_diagonal_affine]
  have hc : embed ⟨-2, 4⟩ = 2 * embed ⟨-1, 2⟩ := by simp [embed_apply]; ring
  simp [referenceNumerator, letters, Matrix.mul_add, Matrix.add_mul, hU, hc]
  module

end Proof.RigidityProjections
