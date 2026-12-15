/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityGramData0
public import Proof.RigidityPositivity0
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityPositivity2

/-! Kernel-checked Gram products and positivity for project-generated block 0. -/

set_option maxRecDepth 100000

@[expose] public section

namespace Proof.RigidityCertificate.Gram0

open Matrix GramData0
open scoped ComplexOrder

private theorem kz_row_0 :
    ∀ j : Fin 52, (k * Data0.z) 0 j = kz 0 j := by
  decide +kernel

private theorem kz_row_1 :
    ∀ j : Fin 52, (k * Data0.z) 1 j = kz 1 j := by
  decide +kernel

private theorem kz_row_2 :
    ∀ j : Fin 52, (k * Data0.z) 2 j = kz 2 j := by
  decide +kernel

private theorem kz_row_3 :
    ∀ j : Fin 52, (k * Data0.z) 3 j = kz 3 j := by
  decide +kernel

private theorem kz_row_4 :
    ∀ j : Fin 52, (k * Data0.z) 4 j = kz 4 j := by
  decide +kernel

private theorem kz_row_5 :
    ∀ j : Fin 52, (k * Data0.z) 5 j = kz 5 j := by
  decide +kernel

private theorem kz_row_6 :
    ∀ j : Fin 52, (k * Data0.z) 6 j = kz 6 j := by
  decide +kernel

private theorem kz_row_7 :
    ∀ j : Fin 52, (k * Data0.z) 7 j = kz 7 j := by
  decide +kernel

private theorem kz_row_8 :
    ∀ j : Fin 52, (k * Data0.z) 8 j = kz 8 j := by
  decide +kernel

private theorem kz_row_9 :
    ∀ j : Fin 52, (k * Data0.z) 9 j = kz 9 j := by
  decide +kernel

private theorem kz_row_10 :
    ∀ j : Fin 52, (k * Data0.z) 10 j = kz 10 j := by
  decide +kernel

private theorem kz_row_11 :
    ∀ j : Fin 52, (k * Data0.z) 11 j = kz 11 j := by
  decide +kernel

private theorem kz_row_12 :
    ∀ j : Fin 52, (k * Data0.z) 12 j = kz 12 j := by
  decide +kernel

private theorem kz_row_13 :
    ∀ j : Fin 52, (k * Data0.z) 13 j = kz 13 j := by
  decide +kernel

private theorem kz_row_14 :
    ∀ j : Fin 52, (k * Data0.z) 14 j = kz 14 j := by
  decide +kernel

private theorem kz_row_15 :
    ∀ j : Fin 52, (k * Data0.z) 15 j = kz 15 j := by
  decide +kernel

private theorem kz_row_16 :
    ∀ j : Fin 52, (k * Data0.z) 16 j = kz 16 j := by
  decide +kernel

private theorem kz_row_17 :
    ∀ j : Fin 52, (k * Data0.z) 17 j = kz 17 j := by
  decide +kernel

private theorem kz_row_18 :
    ∀ j : Fin 52, (k * Data0.z) 18 j = kz 18 j := by
  decide +kernel

private theorem kz_row_19 :
    ∀ j : Fin 52, (k * Data0.z) 19 j = kz 19 j := by
  decide +kernel

private theorem kz_row_20 :
    ∀ j : Fin 52, (k * Data0.z) 20 j = kz 20 j := by
  decide +kernel

private theorem kz_row_21 :
    ∀ j : Fin 52, (k * Data0.z) 21 j = kz 21 j := by
  decide +kernel

private theorem kz_row_22 :
    ∀ j : Fin 52, (k * Data0.z) 22 j = kz 22 j := by
  decide +kernel

private theorem kz_row_23 :
    ∀ j : Fin 52, (k * Data0.z) 23 j = kz 23 j := by
  decide +kernel

private theorem kz_row_24 :
    ∀ j : Fin 52, (k * Data0.z) 24 j = kz 24 j := by
  decide +kernel

private theorem kz_row_25 :
    ∀ j : Fin 52, (k * Data0.z) 25 j = kz 25 j := by
  decide +kernel

private theorem kz_row_26 :
    ∀ j : Fin 52, (k * Data0.z) 26 j = kz 26 j := by
  decide +kernel

private theorem kz_row_27 :
    ∀ j : Fin 52, (k * Data0.z) 27 j = kz 27 j := by
  decide +kernel

private theorem kz_row_28 :
    ∀ j : Fin 52, (k * Data0.z) 28 j = kz 28 j := by
  decide +kernel

private theorem kz_row_29 :
    ∀ j : Fin 52, (k * Data0.z) 29 j = kz 29 j := by
  decide +kernel

private theorem kz_row_30 :
    ∀ j : Fin 52, (k * Data0.z) 30 j = kz 30 j := by
  decide +kernel

private theorem kz_row_31 :
    ∀ j : Fin 52, (k * Data0.z) 31 j = kz 31 j := by
  decide +kernel

private theorem kz_row_32 :
    ∀ j : Fin 52, (k * Data0.z) 32 j = kz 32 j := by
  decide +kernel

private theorem kz_row_33 :
    ∀ j : Fin 52, (k * Data0.z) 33 j = kz 33 j := by
  decide +kernel

private theorem kz_row_34 :
    ∀ j : Fin 52, (k * Data0.z) 34 j = kz 34 j := by
  decide +kernel

private theorem kz_row_35 :
    ∀ j : Fin 52, (k * Data0.z) 35 j = kz 35 j := by
  decide +kernel

private theorem kz_row_36 :
    ∀ j : Fin 52, (k * Data0.z) 36 j = kz 36 j := by
  decide +kernel

private theorem kz_row_37 :
    ∀ j : Fin 52, (k * Data0.z) 37 j = kz 37 j := by
  decide +kernel

private theorem kz_row_38 :
    ∀ j : Fin 52, (k * Data0.z) 38 j = kz 38 j := by
  decide +kernel

private theorem kz_row_39 :
    ∀ j : Fin 52, (k * Data0.z) 39 j = kz 39 j := by
  decide +kernel

private theorem kz_row_40 :
    ∀ j : Fin 52, (k * Data0.z) 40 j = kz 40 j := by
  decide +kernel

private theorem kz_row_41 :
    ∀ j : Fin 52, (k * Data0.z) 41 j = kz 41 j := by
  decide +kernel

private theorem kz_row_42 :
    ∀ j : Fin 52, (k * Data0.z) 42 j = kz 42 j := by
  decide +kernel

private theorem kz_row_43 :
    ∀ j : Fin 52, (k * Data0.z) 43 j = kz 43 j := by
  decide +kernel

private theorem kz_row_44 :
    ∀ j : Fin 52, (k * Data0.z) 44 j = kz 44 j := by
  decide +kernel

private theorem kz_row_45 :
    ∀ j : Fin 52, (k * Data0.z) 45 j = kz 45 j := by
  decide +kernel

private theorem kz_row_46 :
    ∀ j : Fin 52, (k * Data0.z) 46 j = kz 46 j := by
  decide +kernel

private theorem kz_row_47 :
    ∀ j : Fin 52, (k * Data0.z) 47 j = kz 47 j := by
  decide +kernel

private theorem kz_row_48 :
    ∀ j : Fin 52, (k * Data0.z) 48 j = kz 48 j := by
  decide +kernel

private theorem kz_row_49 :
    ∀ j : Fin 52, (k * Data0.z) 49 j = kz 49 j := by
  decide +kernel

private theorem kz_row_50 :
    ∀ j : Fin 52, (k * Data0.z) 50 j = kz 50 j := by
  decide +kernel

private theorem kz_row_51 :
    ∀ j : Fin 52, (k * Data0.z) 51 j = kz 51 j := by
  decide +kernel

private theorem kz_row_52 :
    ∀ j : Fin 52, (k * Data0.z) 52 j = kz 52 j := by
  decide +kernel

private theorem kz_row_53 :
    ∀ j : Fin 52, (k * Data0.z) 53 j = kz 53 j := by
  decide +kernel

private theorem kz_row_54 :
    ∀ j : Fin 52, (k * Data0.z) 54 j = kz 54 j := by
  decide +kernel

private theorem kz_row_55 :
    ∀ j : Fin 52, (k * Data0.z) 55 j = kz 55 j := by
  decide +kernel

private theorem kz_row_56 :
    ∀ j : Fin 52, (k * Data0.z) 56 j = kz 56 j := by
  decide +kernel

private theorem kz_row_57 :
    ∀ j : Fin 52, (k * Data0.z) 57 j = kz 57 j := by
  decide +kernel

private theorem kz_row_58 :
    ∀ j : Fin 52, (k * Data0.z) 58 j = kz 58 j := by
  decide +kernel

private theorem kz_row_59 :
    ∀ j : Fin 52, (k * Data0.z) 59 j = kz 59 j := by
  decide +kernel

private theorem kz_row_60 :
    ∀ j : Fin 52, (k * Data0.z) 60 j = kz 60 j := by
  decide +kernel

theorem kz_eq : (k * Data0.z) = kz := by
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
  · exact kz_row_29 j
  · exact kz_row_30 j
  · exact kz_row_31 j
  · exact kz_row_32 j
  · exact kz_row_33 j
  · exact kz_row_34 j
  · exact kz_row_35 j
  · exact kz_row_36 j
  · exact kz_row_37 j
  · exact kz_row_38 j
  · exact kz_row_39 j
  · exact kz_row_40 j
  · exact kz_row_41 j
  · exact kz_row_42 j
  · exact kz_row_43 j
  · exact kz_row_44 j
  · exact kz_row_45 j
  · exact kz_row_46 j
  · exact kz_row_47 j
  · exact kz_row_48 j
  · exact kz_row_49 j
  · exact kz_row_50 j
  · exact kz_row_51 j
  · exact kz_row_52 j
  · exact kz_row_53 j
  · exact kz_row_54 j
  · exact kz_row_55 j
  · exact kz_row_56 j
  · exact kz_row_57 j
  · exact kz_row_58 j
  · exact kz_row_59 j
  · exact kz_row_60 j

private theorem gram_row_0 :
    ∀ j : Fin 61, (kz * kᴴ) 0 j = rawGram 0 j := by
  decide +kernel

private theorem gram_row_1 :
    ∀ j : Fin 61, (kz * kᴴ) 1 j = rawGram 1 j := by
  decide +kernel

private theorem gram_row_2 :
    ∀ j : Fin 61, (kz * kᴴ) 2 j = rawGram 2 j := by
  decide +kernel

private theorem gram_row_3 :
    ∀ j : Fin 61, (kz * kᴴ) 3 j = rawGram 3 j := by
  decide +kernel

private theorem gram_row_4 :
    ∀ j : Fin 61, (kz * kᴴ) 4 j = rawGram 4 j := by
  decide +kernel

private theorem gram_row_5 :
    ∀ j : Fin 61, (kz * kᴴ) 5 j = rawGram 5 j := by
  decide +kernel

private theorem gram_row_6 :
    ∀ j : Fin 61, (kz * kᴴ) 6 j = rawGram 6 j := by
  decide +kernel

private theorem gram_row_7 :
    ∀ j : Fin 61, (kz * kᴴ) 7 j = rawGram 7 j := by
  decide +kernel

private theorem gram_row_8 :
    ∀ j : Fin 61, (kz * kᴴ) 8 j = rawGram 8 j := by
  decide +kernel

private theorem gram_row_9 :
    ∀ j : Fin 61, (kz * kᴴ) 9 j = rawGram 9 j := by
  decide +kernel

private theorem gram_row_10 :
    ∀ j : Fin 61, (kz * kᴴ) 10 j = rawGram 10 j := by
  decide +kernel

private theorem gram_row_11 :
    ∀ j : Fin 61, (kz * kᴴ) 11 j = rawGram 11 j := by
  decide +kernel

private theorem gram_row_12 :
    ∀ j : Fin 61, (kz * kᴴ) 12 j = rawGram 12 j := by
  decide +kernel

private theorem gram_row_13 :
    ∀ j : Fin 61, (kz * kᴴ) 13 j = rawGram 13 j := by
  decide +kernel

private theorem gram_row_14 :
    ∀ j : Fin 61, (kz * kᴴ) 14 j = rawGram 14 j := by
  decide +kernel

private theorem gram_row_15 :
    ∀ j : Fin 61, (kz * kᴴ) 15 j = rawGram 15 j := by
  decide +kernel

private theorem gram_row_16 :
    ∀ j : Fin 61, (kz * kᴴ) 16 j = rawGram 16 j := by
  decide +kernel

private theorem gram_row_17 :
    ∀ j : Fin 61, (kz * kᴴ) 17 j = rawGram 17 j := by
  decide +kernel

private theorem gram_row_18 :
    ∀ j : Fin 61, (kz * kᴴ) 18 j = rawGram 18 j := by
  decide +kernel

private theorem gram_row_19 :
    ∀ j : Fin 61, (kz * kᴴ) 19 j = rawGram 19 j := by
  decide +kernel

private theorem gram_row_20 :
    ∀ j : Fin 61, (kz * kᴴ) 20 j = rawGram 20 j := by
  decide +kernel

private theorem gram_row_21 :
    ∀ j : Fin 61, (kz * kᴴ) 21 j = rawGram 21 j := by
  decide +kernel

private theorem gram_row_22 :
    ∀ j : Fin 61, (kz * kᴴ) 22 j = rawGram 22 j := by
  decide +kernel

private theorem gram_row_23 :
    ∀ j : Fin 61, (kz * kᴴ) 23 j = rawGram 23 j := by
  decide +kernel

private theorem gram_row_24 :
    ∀ j : Fin 61, (kz * kᴴ) 24 j = rawGram 24 j := by
  decide +kernel

private theorem gram_row_25 :
    ∀ j : Fin 61, (kz * kᴴ) 25 j = rawGram 25 j := by
  decide +kernel

private theorem gram_row_26 :
    ∀ j : Fin 61, (kz * kᴴ) 26 j = rawGram 26 j := by
  decide +kernel

private theorem gram_row_27 :
    ∀ j : Fin 61, (kz * kᴴ) 27 j = rawGram 27 j := by
  decide +kernel

private theorem gram_row_28 :
    ∀ j : Fin 61, (kz * kᴴ) 28 j = rawGram 28 j := by
  decide +kernel

private theorem gram_row_29 :
    ∀ j : Fin 61, (kz * kᴴ) 29 j = rawGram 29 j := by
  decide +kernel

private theorem gram_row_30 :
    ∀ j : Fin 61, (kz * kᴴ) 30 j = rawGram 30 j := by
  decide +kernel

private theorem gram_row_31 :
    ∀ j : Fin 61, (kz * kᴴ) 31 j = rawGram 31 j := by
  decide +kernel

private theorem gram_row_32 :
    ∀ j : Fin 61, (kz * kᴴ) 32 j = rawGram 32 j := by
  decide +kernel

private theorem gram_row_33 :
    ∀ j : Fin 61, (kz * kᴴ) 33 j = rawGram 33 j := by
  decide +kernel

private theorem gram_row_34 :
    ∀ j : Fin 61, (kz * kᴴ) 34 j = rawGram 34 j := by
  decide +kernel

private theorem gram_row_35 :
    ∀ j : Fin 61, (kz * kᴴ) 35 j = rawGram 35 j := by
  decide +kernel

private theorem gram_row_36 :
    ∀ j : Fin 61, (kz * kᴴ) 36 j = rawGram 36 j := by
  decide +kernel

private theorem gram_row_37 :
    ∀ j : Fin 61, (kz * kᴴ) 37 j = rawGram 37 j := by
  decide +kernel

private theorem gram_row_38 :
    ∀ j : Fin 61, (kz * kᴴ) 38 j = rawGram 38 j := by
  decide +kernel

private theorem gram_row_39 :
    ∀ j : Fin 61, (kz * kᴴ) 39 j = rawGram 39 j := by
  decide +kernel

private theorem gram_row_40 :
    ∀ j : Fin 61, (kz * kᴴ) 40 j = rawGram 40 j := by
  decide +kernel

private theorem gram_row_41 :
    ∀ j : Fin 61, (kz * kᴴ) 41 j = rawGram 41 j := by
  decide +kernel

private theorem gram_row_42 :
    ∀ j : Fin 61, (kz * kᴴ) 42 j = rawGram 42 j := by
  decide +kernel

private theorem gram_row_43 :
    ∀ j : Fin 61, (kz * kᴴ) 43 j = rawGram 43 j := by
  decide +kernel

private theorem gram_row_44 :
    ∀ j : Fin 61, (kz * kᴴ) 44 j = rawGram 44 j := by
  decide +kernel

private theorem gram_row_45 :
    ∀ j : Fin 61, (kz * kᴴ) 45 j = rawGram 45 j := by
  decide +kernel

private theorem gram_row_46 :
    ∀ j : Fin 61, (kz * kᴴ) 46 j = rawGram 46 j := by
  decide +kernel

private theorem gram_row_47 :
    ∀ j : Fin 61, (kz * kᴴ) 47 j = rawGram 47 j := by
  decide +kernel

private theorem gram_row_48 :
    ∀ j : Fin 61, (kz * kᴴ) 48 j = rawGram 48 j := by
  decide +kernel

private theorem gram_row_49 :
    ∀ j : Fin 61, (kz * kᴴ) 49 j = rawGram 49 j := by
  decide +kernel

private theorem gram_row_50 :
    ∀ j : Fin 61, (kz * kᴴ) 50 j = rawGram 50 j := by
  decide +kernel

private theorem gram_row_51 :
    ∀ j : Fin 61, (kz * kᴴ) 51 j = rawGram 51 j := by
  decide +kernel

private theorem gram_row_52 :
    ∀ j : Fin 61, (kz * kᴴ) 52 j = rawGram 52 j := by
  decide +kernel

private theorem gram_row_53 :
    ∀ j : Fin 61, (kz * kᴴ) 53 j = rawGram 53 j := by
  decide +kernel

private theorem gram_row_54 :
    ∀ j : Fin 61, (kz * kᴴ) 54 j = rawGram 54 j := by
  decide +kernel

private theorem gram_row_55 :
    ∀ j : Fin 61, (kz * kᴴ) 55 j = rawGram 55 j := by
  decide +kernel

private theorem gram_row_56 :
    ∀ j : Fin 61, (kz * kᴴ) 56 j = rawGram 56 j := by
  decide +kernel

private theorem gram_row_57 :
    ∀ j : Fin 61, (kz * kᴴ) 57 j = rawGram 57 j := by
  decide +kernel

private theorem gram_row_58 :
    ∀ j : Fin 61, (kz * kᴴ) 58 j = rawGram 58 j := by
  decide +kernel

private theorem gram_row_59 :
    ∀ j : Fin 61, (kz * kᴴ) 59 j = rawGram 59 j := by
  decide +kernel

private theorem gram_row_60 :
    ∀ j : Fin 61, (kz * kᴴ) 60 j = rawGram 60 j := by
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
  · exact gram_row_29 j
  · exact gram_row_30 j
  · exact gram_row_31 j
  · exact gram_row_32 j
  · exact gram_row_33 j
  · exact gram_row_34 j
  · exact gram_row_35 j
  · exact gram_row_36 j
  · exact gram_row_37 j
  · exact gram_row_38 j
  · exact gram_row_39 j
  · exact gram_row_40 j
  · exact gram_row_41 j
  · exact gram_row_42 j
  · exact gram_row_43 j
  · exact gram_row_44 j
  · exact gram_row_45 j
  · exact gram_row_46 j
  · exact gram_row_47 j
  · exact gram_row_48 j
  · exact gram_row_49 j
  · exact gram_row_50 j
  · exact gram_row_51 j
  · exact gram_row_52 j
  · exact gram_row_53 j
  · exact gram_row_54 j
  · exact gram_row_55 j
  · exact gram_row_56 j
  · exact gram_row_57 j
  · exact gram_row_58 j
  · exact gram_row_59 j
  · exact gram_row_60 j

theorem rawGram_eq : rawGram = k * Data0.z * kᴴ := by
  rw [kz_eq, gram_eq]

theorem rawGram_posSemidef : (complexMatrix rawGram).PosSemidef := by
  rw [rawGram_eq, complexMatrix_mul, complexMatrix_mul, complexMatrix_conjTranspose]
  exact Positivity0.z_posDef.posSemidef.mul_mul_conjTranspose_same _

end Proof.RigidityCertificate.Gram0
