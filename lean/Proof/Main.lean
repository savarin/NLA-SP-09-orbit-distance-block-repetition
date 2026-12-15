/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UpperBound
public import Proof.LowerBound
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# The theorem (paper, proof of Theorem 1.2)

The lower bound with the constant `C₀` of the upper bound gives, for every small `t > 0`,
`δ(A(t)^{(2)}, B(t)^{(2)})² ≤ 27/13 + C₀ t⁵ < δ(A(t), B(t))²`. Taking square roots and one such
`t` gives the order-18 pair; diagonal matrices are normal, so the catalog's question fails at
`n = 18`, `k = 2`. This file holds only that assembly: its two inputs are open.
-/

@[expose] public section

namespace Proof

open Matrix Filter
open scoped Topology

/-- For every small `t > 0`, doubling strictly decreases the orbit distance of `A(t), B(t)`. -/
theorem strict_decrease_eventually : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    orbitDist (blockRepeat 2 (pairA t)) (blockRepeat 2 (pairB t)) <
      orbitDist (pairA t) (pairB t) := by
  obtain ⟨C₀, hup⟩ := doubled_upper_bound
  filter_upwards [hup, single_lower_bound C₀] with t h₁ h₂
  exact lt_of_pow_lt_pow_left₀ 2 (orbitDist_nonneg _ _) (h₁.trans_lt h₂)

/-- **Theorem 1.2, as stated in `Challenge.lean`.** Some diagonal pair of order 18 has a strictly
smaller orbit distance after doubling. -/
theorem main_theorem : ∃ a b : Fin 18 → ℂ,
    orbitDist (blockRepeat 2 (diagonal a)) (blockRepeat 2 (diagonal b)) <
      orbitDist (diagonal a) (diagonal b) := by
  obtain ⟨t, ht⟩ := strict_decrease_eventually.exists
  exact ⟨diagA t, diagB t, ht⟩

/-- **The catalog's question has a negative answer**: apply it to the pair of `main_theorem`,
with `n = 18` and `k = 2`. -/
theorem question_false :
    ¬ ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 ≤ k → ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      A * Aᴴ = Aᴴ * A → B * Bᴴ = Bᴴ * B →
        orbitDist (blockRepeat k A) (blockRepeat k B) = orbitDist A B := by
  intro h
  obtain ⟨a, b, hlt⟩ := main_theorem
  have hnormal : ∀ d : Fin 18 → ℂ,
      diagonal d * (diagonal d)ᴴ = (diagonal d)ᴴ * diagonal d := by
    intro d
    rw [diagonal_conjTranspose]
    exact (commute_diagonal d (star d)).eq
  exact hlt.ne
    (h 18 (by norm_num) 2 (by norm_num) (diagonal a) (diagonal b) (hnormal a) (hnormal b))

end Proof
