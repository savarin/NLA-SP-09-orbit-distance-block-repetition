/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UpperGram3

/-! Exact Taylor and Gram coefficients for the twelve doubled matching triples. -/

@[expose] public section

namespace Proof.UpperWitness

open Matrix UpperGeometry
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 0 in
-- Finite field arithmetic is split into separate modules to stay below the shared 8-GiB cap.
set_option maxRecDepth 10000 in
theorem gram_coefficient_4 (p : Fin 12) :
    (Dᴴ * UpperWitnessData.D4 p + (UpperWitnessData.D2 p)ᴴ * UpperWitnessData.D2 p +
      (UpperWitnessData.D4 p)ᴴ * D) +
      (5 / 26 : ℝ) • (refNᴴ * UpperWitnessData.W4 p +
        (UpperWitnessData.W2 p)ᴴ * UpperWitnessData.W2 p +
        (UpperWitnessData.W4 p)ᴴ * refN) = 0 := by
  simp only [D, refD_eq]
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;> upper_witness_arithmetic

end Proof.UpperWitness
