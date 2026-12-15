/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UpperCoeff2

/-! Exact Taylor and Gram coefficients for the twelve doubled matching triples. -/

@[expose] public section

namespace Proof.UpperWitness

open Matrix UpperGeometry
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 0 in
-- Finite field arithmetic is split into separate modules to stay below the shared 8-GiB cap.
set_option maxRecDepth 10000 in
theorem third_coefficient (p : Fin 12) :
    L3 p + N3 p + (UpperWitnessData.X3 p * C - C * UpperWitnessData.X3 p) =
      UpperWitnessData.D3 p := by
  simp only [C, D, refD_eq]
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;> upper_witness_arithmetic

end Proof.UpperWitness
