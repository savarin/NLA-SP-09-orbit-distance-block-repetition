/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

import Proof.UpperSkew4

/-! Altering the second-order coefficient or the generator breaks its required identity. -/

namespace Proof.UpperNegative
open Matrix UpperWitness UpperGeometry RigidityCertificate.MatrixUnits

theorem changed_coefficient_rejected :
    L2 0 + N2 0 + (UpperWitnessData.X2 0 * C - C * UpperWitnessData.X2 0) ≠
      UpperWitnessData.D2 0 + unit 0 0 := by
  intro he
  have h := congrArg (fun M => M 0 0) he
  norm_num [L2, N2, triple_values, tripleValues, UpperWitnessData.X2, UpperWitnessData.D2,
    unit, Matrix.single, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct] at h

theorem changed_generator_rejected :
    (UpperWitnessData.X2 0 + 1)ᴴ ≠ -(UpperWitnessData.X2 0 + 1) := by
  intro he
  have h := congrArg (fun M => M 0 0) he
  norm_num [UpperWitnessData.X2, conjTranspose_apply] at h

#print axioms changed_coefficient_rejected
#print axioms changed_generator_rejected
end Proof.UpperNegative
