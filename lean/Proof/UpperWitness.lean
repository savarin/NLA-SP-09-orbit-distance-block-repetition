/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UpperGram4

/-! Exact Taylor and Gram coefficients for the twelve doubled matching triples. -/

@[expose] public section

namespace Proof.UpperWitness

open Matrix UpperGeometry

theorem generators_skew (p : Fin 12) :
    (UpperWitnessData.X2 p)ᴴ = -UpperWitnessData.X2 p ∧
    (UpperWitnessData.X3 p)ᴴ = -UpperWitnessData.X3 p ∧
    (UpperWitnessData.X4 p)ᴴ = -UpperWitnessData.X4 p := by
  exact ⟨generator_skew_2 p, generator_skew_3 p, generator_skew_4 p⟩

theorem gram_coefficients (p : Fin 12) :
    (Dᴴ * UpperWitnessData.D2 p + (UpperWitnessData.D2 p)ᴴ * D) +
      (5 / 26 : ℝ) • (refNᴴ * UpperWitnessData.W2 p + (UpperWitnessData.W2 p)ᴴ * refN) = 0 ∧
    (Dᴴ * UpperWitnessData.D3 p + (UpperWitnessData.D3 p)ᴴ * D) +
      (5 / 26 : ℝ) • (refNᴴ * UpperWitnessData.W3 p + (UpperWitnessData.W3 p)ᴴ * refN) = 0 ∧
    (Dᴴ * UpperWitnessData.D4 p + (UpperWitnessData.D2 p)ᴴ * UpperWitnessData.D2 p +
      (UpperWitnessData.D4 p)ᴴ * D) +
      (5 / 26 : ℝ) • (refNᴴ * UpperWitnessData.W4 p +
        (UpperWitnessData.W2 p)ᴴ * UpperWitnessData.W2 p +
        (UpperWitnessData.W4 p)ᴴ * refN) = 0 := by
  exact ⟨gram_coefficient_2 p, gram_coefficient_3 p, gram_coefficient_4 p⟩

end Proof.UpperWitness
