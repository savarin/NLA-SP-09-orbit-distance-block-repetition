/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Proof.RigidityLowerCertificate
public import Proof.RigidityOptimizerRelations
public import Proof.RigidityModel
public import Proof.RigidityRepresentation
public import Proof.RigidityMatrixUnits

/-!
# Rigidity (paper, Theorem 3.1, cited)

The three-point theorem: for every `m ≥ 1`, the squared orbit distance between `m` copies of
`A₀` and `m` copies of `-A₀` is `γ = 27/13`, and every unitary attaining it is `V (I_m ⊗ R) W`
with `V`, `W` block diagonal for the three eigenspaces of `A₀`.

This is the one input the paper does not prove. Its lower bound now uses the exact integer
trace certificate checked by Lean in `RigidityLowerCertificate`. The coefficient positivity,
trace identity and relation-kernel calculations are checked by the kernel. The optimizer
classification uses the forced relations and the explicit matrix-unit conjugator.

`blockRepeat m` puts the copy index first (`I_m ⊗ A₀`), while the cited theorem writes `A₀ ⊗ I_m`;
the two differ by a fixed permutation. Block diagonal for the eigenspaces means that entries
between different positions `p.2 ≠ q.2` vanish.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped Matrix.Norms.L2Operator

/-- **Rigidity, the value from above.** `δ(I_m ⊗ A₀, I_m ⊗ (-A₀))² ≤ 27/13`, attained by
`I_m ⊗ R`. -/
theorem rigidity_value_le (m : ℕ) :
    orbitDist (blockRepeat m refA) (blockRepeat m (-refA)) ^ 2 ≤ 27 / 13 := by
  have hU : (blockRepeat m refR)ᴴ * blockRepeat m refR = 1 := by
    rw [blockRepeat_conjTranspose, blockRepeat_mul, refR_unitary, blockRepeat_one]
  have h1 := orbitDist_le (blockRepeat m refA) (blockRepeat m (-refA)) _ hU
  rw [blockRepeat_conjTranspose, blockRepeat_mul, blockRepeat_mul, ← blockRepeat_sub] at h1
  have hg : (blockRepeat m (refA - refRᴴ * (-refA) * refR))ᴴ *
        blockRepeat m (refA - refRᴴ * (-refA) * refR) +
      ((5 / 26 : ℝ) : ℂ) • ((blockRepeat m refN)ᴴ * blockRepeat m refN) =
      ((27 / 13 : ℝ) : ℂ) • 1 := by
    rw [blockRepeat_conjTranspose, blockRepeat_conjTranspose, blockRepeat_mul, blockRepeat_mul,
      ← blockRepeat_smul, ← blockRepeat_add, refD_gram, blockRepeat_smul, blockRepeat_one]
  have h2 := norm_sq_le_of_gram _ _ _ _ (by norm_num) (by norm_num) hg
  calc orbitDist (blockRepeat m refA) (blockRepeat m (-refA)) ^ 2
      ≤ ‖blockRepeat m (refA - refRᴴ * (-refA) * refR)‖ ^ 2 :=
        pow_le_pow_left₀ (orbitDist_nonneg _ _) h1 2
    _ ≤ 27 / 13 := by norm_num at h2 ⊢; exact h2

/-- **Rigidity, the value from below** (the certificate's part):
`27/13 ≤ δ(I_m ⊗ A₀, I_m ⊗ (-A₀))²` for every `m ≥ 1`. -/
theorem rigidity_value_ge (m : ℕ) (hm : 0 < m) :
    27 / 13 ≤ orbitDist (blockRepeat m refA) (blockRepeat m (-refA)) ^ 2 := by
  obtain ⟨U, hU, hmin⟩ := orbitDist_attained (blockRepeat m refA) (blockRepeat m (-refA))
  rw [← hmin]
  exact RigidityCertificate.Lower.reference_norm_sq_ge m hm U hU

/-- **Rigidity, the value.** `δ(I_m ⊗ A₀, I_m ⊗ (-A₀))² = 27/13` for every `m ≥ 1`. -/
theorem rigidity_value (m : ℕ) (hm : 0 < m) :
    orbitDist (blockRepeat m refA) (blockRepeat m (-refA)) ^ 2 = 27 / 13 :=
  le_antisymm (rigidity_value_le m) (rigidity_value_ge m hm)

/-- **Rigidity, the optimizers.** A unitary with `‖I_m ⊗ A₀ - Uᴴ (I_m ⊗ (-A₀)) U‖² ≤ 27/13` is
`V (I_m ⊗ R) W` for unitaries `V`, `W` that are block diagonal for the eigenspaces of `A₀`. -/
theorem rigidity_optimizers (m : ℕ) (U : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ)
    (hU : Uᴴ * U = 1)
    (hopt : ‖blockRepeat m refA - Uᴴ * blockRepeat m (-refA) * U‖ ^ 2 ≤ 27 / 13) :
    ∃ V W : Matrix (Fin m × Fin 3) (Fin m × Fin 3) ℂ, Vᴴ * V = 1 ∧ Wᴴ * W = 1 ∧
      (∀ p q : Fin m × Fin 3, p.2 ≠ q.2 → V p q = 0) ∧
      (∀ p q : Fin m × Fin 3, p.2 ≠ q.2 → W p q = 0) ∧
      U = V * blockRepeat m refR * W := by
  by_cases hm : 0 < m
  · exact RigidityCertificate.MatrixUnits.classification_positive m hm U hU hopt
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    refine ⟨1, 1, by simp, by simp, ?_, ?_, ?_⟩
    · intro p q _
      exact Fin.elim0 p.1
    · intro p q _
      exact Fin.elim0 p.1
    · exact Subsingleton.elim _ _

end Proof
