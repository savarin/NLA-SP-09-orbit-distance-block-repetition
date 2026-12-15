/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UpperCoeff3

/-! Exact Taylor and Gram coefficients for the twelve doubled matching triples. -/

@[expose] public section

namespace Proof.UpperWitness

open Matrix UpperGeometry
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 0 in
-- Finite field arithmetic is split into separate modules to stay below the shared 8-GiB cap.
set_option maxRecDepth 10000 in
theorem fourth_coefficient (p : Fin 12) :
    L4 p + N4 p + (UpperWitnessData.X4 p * C - C * UpperWitnessData.X4 p) +
      (UpperWitnessData.X2 p * N2 p - N2 p * UpperWitnessData.X2 p) +
      (1 / 2 : ℝ) • (UpperWitnessData.X2 p *
        (UpperWitnessData.X2 p * C - C * UpperWitnessData.X2 p) -
        (UpperWitnessData.X2 p * C - C * UpperWitnessData.X2 p) * UpperWitnessData.X2 p) =
      UpperWitnessData.D4 p := by
  simp only [C, D, refD_eq]
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;> upper_witness_arithmetic

end Proof.UpperWitness
