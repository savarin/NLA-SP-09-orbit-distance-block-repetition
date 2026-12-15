/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UpperWitnessData
public import Proof.Matching

/-! Exact Taylor and Gram coefficients for the twelve doubled matching triples. -/

@[expose] public section

namespace Proof.UpperWitness

open Matrix UpperGeometry
open RigidityCertificate.MatrixUnits
open scoped Matrix.Norms.L2Operator

noncomputable def position (p : Fin 12) : Fin 2 × Fin 6 :=
  (⟨p.val / 6, by omega⟩, ⟨p.val % 6, Nat.mod_lt _ (by decide)⟩)

noncomputable def triple (p : Fin 12) : Fin 3 → ℤ :=
  ![lists 0 (position p).2, lists 1 (matchY (position p)).2, lists 2 (matchZ (position p)).2]

def tripleValues : Fin 12 → Fin 3 → ℤ :=
  ![![0, 0, 0],
    ![34, -34, 0],
    ![69, -68, -1],
    ![60, -59, -1],
    ![55, -50, -5],
    ![30, -25, -5],
    ![0, -34, 34],
    ![34, -68, 34],
    ![69, -59, -10],
    ![60, -50, -10],
    ![55, -25, -30],
    ![30, 0, -30]]

theorem triple_values (p : Fin 12) : triple p = tripleValues p := by
  revert p
  decide +kernel

theorem triple_sum (p : Fin 12) : triple p 0 + triple p 1 + triple p 2 = 0 := by
  fin_cases p <;> decide +kernel

noncomputable def L2 (p : Fin 12) : Matrix (Fin 3) (Fin 3) ℂ :=
  (etaCoeff 0 * (bCoeff 0 : ℂ) * (triple p 0 : ℂ) ^ 2) • unit 0 0 +
  (etaCoeff 1 * (bCoeff 1 : ℂ) * (triple p 1 : ℂ) ^ 2) • unit 1 1

noncomputable def L3 (p : Fin 12) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((triple p 0 : ℂ) / (dCoeff 0 : ℂ)) • unit 0 0 +
  ((triple p 1 : ℂ) / (dCoeff 1 : ℂ)) • unit 1 1

noncomputable def L4 (p : Fin 12) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((eCoeff 0 : ℂ) * (triple p 0 : ℂ) ^ 4 / (dCoeff 0 : ℂ)) • unit 0 0 +
  ((eCoeff 1 : ℂ) * (triple p 1 : ℂ) ^ 4 / (dCoeff 1 : ℂ)) • unit 1 1

noncomputable def N2 (p : Fin 12) : Matrix (Fin 3) (Fin 3) ℂ :=
  (etaCoeff 2 * (bCoeff 2 : ℂ) * (triple p 2 : ℂ) ^ 2) • (refRᴴ * unit 0 0 * refR)
noncomputable def N3 (p : Fin 12) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((triple p 2 : ℂ) / (dCoeff 2 : ℂ)) • (refRᴴ * unit 0 0 * refR)
noncomputable def N4 (p : Fin 12) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((eCoeff 2 : ℂ) * (triple p 2 : ℂ) ^ 4 / (dCoeff 2 : ℂ)) • (refRᴴ * unit 0 0 * refR)

macro "upper_witness_arithmetic" : tactic => `(tactic| (
  norm_num [L2, L3, L4, N2, N3, N4, triple_values, tripleValues,
    UpperWitnessData.X2, UpperWitnessData.X3, UpperWitnessData.X4,
    UpperWitnessData.D2, UpperWitnessData.D3, UpperWitnessData.D4,
    UpperWitnessData.W2, UpperWitnessData.W3, UpperWitnessData.W4,
    unit, Matrix.single, refR_eq, refN, refA, centre, etaCoeff,
    bCoeff, dCoeff, eCoeff, kappa, kDiag, q2, q5, iSqrt3,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
    Matrix.vecMul, dotProduct, Matrix.of_apply] <;> upper_roots))

end Proof.UpperWitness
