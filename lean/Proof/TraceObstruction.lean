/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.Matching

/-!
# The trace obstruction (supporting; paper, Section 6)

The fourth-order term of the lower bound is `κ (2 Σ_{i<j} tr(Y_i² Y_j²) - Σ_i tr(Y_i⁴))`. When
`Y₃ = -(Y₁ + Y₂)`, trace cyclicity reduces it to `2 tr(Y₁² Y₂²) - 2 tr(Y₁ Y₂ Y₁ Y₂)`, and for
Hermitian `Y₁, Y₂` that is `tr([Y₁, Y₂]ᴴ [Y₁, Y₂])`, which vanishes only if they commute. The
scalar case is the cancellation used in the upper bound (paper, Section 5).
-/

@[expose] public section

namespace Proof

open Matrix

/-- Rotating a word of length four does not change its trace. -/
theorem trace_rot4 {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    trace (A * B * C * D) = trace (B * C * D * A) := by
  rw [show A * B * C * D = A * (B * C * D) by simp only [mul_assoc], trace_mul_comm]

/-- **Cancellation of the fourth powers.** With `Y₃ = -(Y₁ + Y₂)`,
`2 Σ_{i<j} tr(Y_i² Y_j²) - Σ_i tr(Y_i⁴) = 2 tr(Y₁² Y₂²) - 2 tr(Y₁ Y₂ Y₁ Y₂)`. -/
theorem trace_obstruction_identity {n : ℕ} (Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ) :
    2 * (trace (Y₁ ^ 2 * Y₂ ^ 2) + trace (Y₁ ^ 2 * (-(Y₁ + Y₂)) ^ 2) +
        trace (Y₂ ^ 2 * (-(Y₁ + Y₂)) ^ 2)) -
      (trace (Y₁ ^ 4) + trace (Y₂ ^ 4) + trace ((-(Y₁ + Y₂)) ^ 4)) =
    2 * trace (Y₁ ^ 2 * Y₂ ^ 2) - 2 * trace (Y₁ * Y₂ * Y₁ * Y₂) := by
  have h2 : (-(Y₁ + Y₂)) ^ 2 = (Y₁ + Y₂) ^ 2 := neg_sq _
  have h4 : (-(Y₁ + Y₂)) ^ 4 = (Y₁ + Y₂) ^ 4 := Even.neg_pow (by decide) _
  rw [h2, h4]
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, ← mul_assoc, trace_add]
  have r := trace_rot4 (n := n)
  rw [← r Y₁ Y₁ Y₁ Y₂, ← (r Y₁ Y₁ Y₁ Y₂).trans (r Y₁ Y₁ Y₂ Y₁), r Y₂ Y₁ Y₁ Y₁,
    ← r Y₁ Y₁ Y₂ Y₂, ← (r Y₁ Y₁ Y₂ Y₂).trans (r Y₁ Y₂ Y₂ Y₁), r Y₂ Y₁ Y₁ Y₂,
    r Y₂ Y₁ Y₂ Y₁, r Y₂ Y₁ Y₂ Y₂, ← (r Y₁ Y₂ Y₂ Y₂).trans (r Y₂ Y₂ Y₂ Y₁),
    ← r Y₁ Y₂ Y₂ Y₂]
  ring

/-- **The commutator square.** For Hermitian `Y₁, Y₂`,
`2 tr(Y₁² Y₂²) - 2 tr(Y₁ Y₂ Y₁ Y₂) = tr([Y₁, Y₂]ᴴ [Y₁, Y₂])`. -/
theorem commutator_trace {n : ℕ} (Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ) (h₁ : Y₁ᴴ = Y₁)
    (h₂ : Y₂ᴴ = Y₂) :
    2 * trace (Y₁ ^ 2 * Y₂ ^ 2) - 2 * trace (Y₁ * Y₂ * Y₁ * Y₂) =
      trace ((Y₁ * Y₂ - Y₂ * Y₁)ᴴ * (Y₁ * Y₂ - Y₂ * Y₁)) := by
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, h₁, h₂]
  simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, ← mul_assoc, trace_sub]
  have r := trace_rot4 (n := n)
  rw [r Y₂ Y₁ Y₁ Y₂, r Y₂ Y₁ Y₂ Y₁, ← r Y₁ Y₁ Y₂ Y₂]
  ring

end Proof
