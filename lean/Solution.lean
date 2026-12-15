/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof

/-!
# Unitary-orbit distance under finite block repetition (Solution)

Repeats `Challenge.lean` word for word, definitions included, and proves each theorem from the
proof library under `lean/Proof/`.
-/

@[expose] public section

namespace NLA.SP09

open Matrix
open scoped Matrix.Norms.L2Operator

/-- `δ(A, B)`: the distance in the operator norm between the unitary similarity orbits of `A`
and `B`, the infimum of `‖A - Uᴴ * B * U‖` over all `U` with `Uᴴ * U = 1`. -/
noncomputable def orbitDist {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) : ℝ :=
  ⨅ U : {U : Matrix ι ι ℂ // Uᴴ * U = 1}, ‖A - (U.val)ᴴ * B * U.val‖

/-- The block repetition `A^{(k)} = I_k ⊗ A`: rows and columns are indexed by pairs
(copy, index), and the entry is `A`'s when both lie in the same copy, `0` otherwise. -/
noncomputable def blockRepeat {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ :=
  Matrix.of fun (p q : Fin k × Fin n) => if p.1 = q.1 then A p.2 q.2 else 0

/-- **SP-09 fails at order 18.** There are diagonal matrices `A = diag(a)` and `B = diag(b)` of
order 18 whose orbit distance strictly decreases when both are repeated twice. -/
theorem doubling_decreases_orbit_distance :
    ∃ a b : Fin 18 → ℂ,
      orbitDist (blockRepeat 2 (diagonal a)) (blockRepeat 2 (diagonal b)) <
        orbitDist (diagonal a) (diagonal b) :=
  Proof.main_theorem

/-- **The catalog's question has a negative answer.** It is not true that for every `n ≥ 3`,
every `k ≥ 2` and all normal `A`, `B` of order `n`, repetition preserves the orbit distance. -/
theorem block_repetition_question_false :
    ¬ ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 ≤ k → ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      A * Aᴴ = Aᴴ * A → B * Bᴴ = Bᴴ * B →
        orbitDist (blockRepeat k A) (blockRepeat k B) = orbitDist A B :=
  Proof.question_false

end NLA.SP09
