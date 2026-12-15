/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityGramData1
public import Proof.RigidityPositivity1
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityGram0

/-! Kernel-checked Gram products and positivity for project-generated block 1. -/

set_option maxRecDepth 100000

@[expose] public section

namespace Proof.RigidityCertificate.Gram1

open Matrix GramData1
open scoped ComplexOrder

private theorem kz_row_0 :
    ∀ j : Fin 26, (k * Data1.z) 0 j = kz 0 j := by
  decide +kernel

private theorem kz_row_1 :
    ∀ j : Fin 26, (k * Data1.z) 1 j = kz 1 j := by
  decide +kernel

private theorem kz_row_2 :
    ∀ j : Fin 26, (k * Data1.z) 2 j = kz 2 j := by
  decide +kernel

private theorem kz_row_3 :
    ∀ j : Fin 26, (k * Data1.z) 3 j = kz 3 j := by
  decide +kernel

private theorem kz_row_4 :
    ∀ j : Fin 26, (k * Data1.z) 4 j = kz 4 j := by
  decide +kernel

private theorem kz_row_5 :
    ∀ j : Fin 26, (k * Data1.z) 5 j = kz 5 j := by
  decide +kernel

private theorem kz_row_6 :
    ∀ j : Fin 26, (k * Data1.z) 6 j = kz 6 j := by
  decide +kernel

private theorem kz_row_7 :
    ∀ j : Fin 26, (k * Data1.z) 7 j = kz 7 j := by
  decide +kernel

private theorem kz_row_8 :
    ∀ j : Fin 26, (k * Data1.z) 8 j = kz 8 j := by
  decide +kernel

private theorem kz_row_9 :
    ∀ j : Fin 26, (k * Data1.z) 9 j = kz 9 j := by
  decide +kernel

private theorem kz_row_10 :
    ∀ j : Fin 26, (k * Data1.z) 10 j = kz 10 j := by
  decide +kernel

private theorem kz_row_11 :
    ∀ j : Fin 26, (k * Data1.z) 11 j = kz 11 j := by
  decide +kernel

private theorem kz_row_12 :
    ∀ j : Fin 26, (k * Data1.z) 12 j = kz 12 j := by
  decide +kernel

private theorem kz_row_13 :
    ∀ j : Fin 26, (k * Data1.z) 13 j = kz 13 j := by
  decide +kernel

private theorem kz_row_14 :
    ∀ j : Fin 26, (k * Data1.z) 14 j = kz 14 j := by
  decide +kernel

private theorem kz_row_15 :
    ∀ j : Fin 26, (k * Data1.z) 15 j = kz 15 j := by
  decide +kernel

private theorem kz_row_16 :
    ∀ j : Fin 26, (k * Data1.z) 16 j = kz 16 j := by
  decide +kernel

private theorem kz_row_17 :
    ∀ j : Fin 26, (k * Data1.z) 17 j = kz 17 j := by
  decide +kernel

private theorem kz_row_18 :
    ∀ j : Fin 26, (k * Data1.z) 18 j = kz 18 j := by
  decide +kernel

private theorem kz_row_19 :
    ∀ j : Fin 26, (k * Data1.z) 19 j = kz 19 j := by
  decide +kernel

private theorem kz_row_20 :
    ∀ j : Fin 26, (k * Data1.z) 20 j = kz 20 j := by
  decide +kernel

private theorem kz_row_21 :
    ∀ j : Fin 26, (k * Data1.z) 21 j = kz 21 j := by
  decide +kernel

private theorem kz_row_22 :
    ∀ j : Fin 26, (k * Data1.z) 22 j = kz 22 j := by
  decide +kernel

private theorem kz_row_23 :
    ∀ j : Fin 26, (k * Data1.z) 23 j = kz 23 j := by
  decide +kernel

private theorem kz_row_24 :
    ∀ j : Fin 26, (k * Data1.z) 24 j = kz 24 j := by
  decide +kernel

private theorem kz_row_25 :
    ∀ j : Fin 26, (k * Data1.z) 25 j = kz 25 j := by
  decide +kernel

private theorem kz_row_26 :
    ∀ j : Fin 26, (k * Data1.z) 26 j = kz 26 j := by
  decide +kernel

private theorem kz_row_27 :
    ∀ j : Fin 26, (k * Data1.z) 27 j = kz 27 j := by
  decide +kernel

private theorem kz_row_28 :
    ∀ j : Fin 26, (k * Data1.z) 28 j = kz 28 j := by
  decide +kernel

theorem kz_eq : (k * Data1.z) = kz := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact kz_row_0 j
  · exact kz_row_1 j
  · exact kz_row_2 j
  · exact kz_row_3 j
  · exact kz_row_4 j
  · exact kz_row_5 j
  · exact kz_row_6 j
  · exact kz_row_7 j
  · exact kz_row_8 j
  · exact kz_row_9 j
  · exact kz_row_10 j
  · exact kz_row_11 j
  · exact kz_row_12 j
  · exact kz_row_13 j
  · exact kz_row_14 j
  · exact kz_row_15 j
  · exact kz_row_16 j
  · exact kz_row_17 j
  · exact kz_row_18 j
  · exact kz_row_19 j
  · exact kz_row_20 j
  · exact kz_row_21 j
  · exact kz_row_22 j
  · exact kz_row_23 j
  · exact kz_row_24 j
  · exact kz_row_25 j
  · exact kz_row_26 j
  · exact kz_row_27 j
  · exact kz_row_28 j

private theorem gram_row_0 :
    ∀ j : Fin 29, (kz * kᴴ) 0 j = rawGram 0 j := by
  decide +kernel

private theorem gram_row_1 :
    ∀ j : Fin 29, (kz * kᴴ) 1 j = rawGram 1 j := by
  decide +kernel

private theorem gram_row_2 :
    ∀ j : Fin 29, (kz * kᴴ) 2 j = rawGram 2 j := by
  decide +kernel

private theorem gram_row_3 :
    ∀ j : Fin 29, (kz * kᴴ) 3 j = rawGram 3 j := by
  decide +kernel

private theorem gram_row_4 :
    ∀ j : Fin 29, (kz * kᴴ) 4 j = rawGram 4 j := by
  decide +kernel

private theorem gram_row_5 :
    ∀ j : Fin 29, (kz * kᴴ) 5 j = rawGram 5 j := by
  decide +kernel

private theorem gram_row_6 :
    ∀ j : Fin 29, (kz * kᴴ) 6 j = rawGram 6 j := by
  decide +kernel

private theorem gram_row_7 :
    ∀ j : Fin 29, (kz * kᴴ) 7 j = rawGram 7 j := by
  decide +kernel

private theorem gram_row_8 :
    ∀ j : Fin 29, (kz * kᴴ) 8 j = rawGram 8 j := by
  decide +kernel

private theorem gram_row_9 :
    ∀ j : Fin 29, (kz * kᴴ) 9 j = rawGram 9 j := by
  decide +kernel

private theorem gram_row_10 :
    ∀ j : Fin 29, (kz * kᴴ) 10 j = rawGram 10 j := by
  decide +kernel

private theorem gram_row_11 :
    ∀ j : Fin 29, (kz * kᴴ) 11 j = rawGram 11 j := by
  decide +kernel

private theorem gram_row_12 :
    ∀ j : Fin 29, (kz * kᴴ) 12 j = rawGram 12 j := by
  decide +kernel

private theorem gram_row_13 :
    ∀ j : Fin 29, (kz * kᴴ) 13 j = rawGram 13 j := by
  decide +kernel

private theorem gram_row_14 :
    ∀ j : Fin 29, (kz * kᴴ) 14 j = rawGram 14 j := by
  decide +kernel

private theorem gram_row_15 :
    ∀ j : Fin 29, (kz * kᴴ) 15 j = rawGram 15 j := by
  decide +kernel

private theorem gram_row_16 :
    ∀ j : Fin 29, (kz * kᴴ) 16 j = rawGram 16 j := by
  decide +kernel

private theorem gram_row_17 :
    ∀ j : Fin 29, (kz * kᴴ) 17 j = rawGram 17 j := by
  decide +kernel

private theorem gram_row_18 :
    ∀ j : Fin 29, (kz * kᴴ) 18 j = rawGram 18 j := by
  decide +kernel

private theorem gram_row_19 :
    ∀ j : Fin 29, (kz * kᴴ) 19 j = rawGram 19 j := by
  decide +kernel

private theorem gram_row_20 :
    ∀ j : Fin 29, (kz * kᴴ) 20 j = rawGram 20 j := by
  decide +kernel

private theorem gram_row_21 :
    ∀ j : Fin 29, (kz * kᴴ) 21 j = rawGram 21 j := by
  decide +kernel

private theorem gram_row_22 :
    ∀ j : Fin 29, (kz * kᴴ) 22 j = rawGram 22 j := by
  decide +kernel

private theorem gram_row_23 :
    ∀ j : Fin 29, (kz * kᴴ) 23 j = rawGram 23 j := by
  decide +kernel

private theorem gram_row_24 :
    ∀ j : Fin 29, (kz * kᴴ) 24 j = rawGram 24 j := by
  decide +kernel

private theorem gram_row_25 :
    ∀ j : Fin 29, (kz * kᴴ) 25 j = rawGram 25 j := by
  decide +kernel

private theorem gram_row_26 :
    ∀ j : Fin 29, (kz * kᴴ) 26 j = rawGram 26 j := by
  decide +kernel

private theorem gram_row_27 :
    ∀ j : Fin 29, (kz * kᴴ) 27 j = rawGram 27 j := by
  decide +kernel

private theorem gram_row_28 :
    ∀ j : Fin 29, (kz * kᴴ) 28 j = rawGram 28 j := by
  decide +kernel

theorem gram_eq : (kz * kᴴ) = rawGram := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact gram_row_0 j
  · exact gram_row_1 j
  · exact gram_row_2 j
  · exact gram_row_3 j
  · exact gram_row_4 j
  · exact gram_row_5 j
  · exact gram_row_6 j
  · exact gram_row_7 j
  · exact gram_row_8 j
  · exact gram_row_9 j
  · exact gram_row_10 j
  · exact gram_row_11 j
  · exact gram_row_12 j
  · exact gram_row_13 j
  · exact gram_row_14 j
  · exact gram_row_15 j
  · exact gram_row_16 j
  · exact gram_row_17 j
  · exact gram_row_18 j
  · exact gram_row_19 j
  · exact gram_row_20 j
  · exact gram_row_21 j
  · exact gram_row_22 j
  · exact gram_row_23 j
  · exact gram_row_24 j
  · exact gram_row_25 j
  · exact gram_row_26 j
  · exact gram_row_27 j
  · exact gram_row_28 j

theorem rawGram_eq : rawGram = k * Data1.z * kᴴ := by
  rw [kz_eq, gram_eq]

theorem rawGram_posSemidef : (complexMatrix rawGram).PosSemidef := by
  rw [rawGram_eq, complexMatrix_mul, complexMatrix_mul, complexMatrix_conjTranspose]
  exact Positivity1.z_posDef.posSemidef.mul_mul_conjTranspose_same _

end Proof.RigidityCertificate.Gram1
