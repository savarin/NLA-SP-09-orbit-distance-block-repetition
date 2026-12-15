/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityData0
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityTraceData2

/-! Kernel-checked positivity of project-generated coefficient block 0. -/

set_option maxRecDepth 100000

@[expose] public section

namespace Proof.RigidityCertificate.Positivity0

open Matrix Data0
open scoped ComplexOrder

private theorem zs_row_0 : ∀ j : Fin 52, (z * s) 0 j = zs 0 j := by
  decide +kernel

private theorem zs_row_1 : ∀ j : Fin 52, (z * s) 1 j = zs 1 j := by
  decide +kernel

private theorem zs_row_2 : ∀ j : Fin 52, (z * s) 2 j = zs 2 j := by
  decide +kernel

private theorem zs_row_3 : ∀ j : Fin 52, (z * s) 3 j = zs 3 j := by
  decide +kernel

private theorem zs_row_4 : ∀ j : Fin 52, (z * s) 4 j = zs 4 j := by
  decide +kernel

private theorem zs_row_5 : ∀ j : Fin 52, (z * s) 5 j = zs 5 j := by
  decide +kernel

private theorem zs_row_6 : ∀ j : Fin 52, (z * s) 6 j = zs 6 j := by
  decide +kernel

private theorem zs_row_7 : ∀ j : Fin 52, (z * s) 7 j = zs 7 j := by
  decide +kernel

private theorem zs_row_8 : ∀ j : Fin 52, (z * s) 8 j = zs 8 j := by
  decide +kernel

private theorem zs_row_9 : ∀ j : Fin 52, (z * s) 9 j = zs 9 j := by
  decide +kernel

private theorem zs_row_10 : ∀ j : Fin 52, (z * s) 10 j = zs 10 j := by
  decide +kernel

private theorem zs_row_11 : ∀ j : Fin 52, (z * s) 11 j = zs 11 j := by
  decide +kernel

private theorem zs_row_12 : ∀ j : Fin 52, (z * s) 12 j = zs 12 j := by
  decide +kernel

private theorem zs_row_13 : ∀ j : Fin 52, (z * s) 13 j = zs 13 j := by
  decide +kernel

private theorem zs_row_14 : ∀ j : Fin 52, (z * s) 14 j = zs 14 j := by
  decide +kernel

private theorem zs_row_15 : ∀ j : Fin 52, (z * s) 15 j = zs 15 j := by
  decide +kernel

private theorem zs_row_16 : ∀ j : Fin 52, (z * s) 16 j = zs 16 j := by
  decide +kernel

private theorem zs_row_17 : ∀ j : Fin 52, (z * s) 17 j = zs 17 j := by
  decide +kernel

private theorem zs_row_18 : ∀ j : Fin 52, (z * s) 18 j = zs 18 j := by
  decide +kernel

private theorem zs_row_19 : ∀ j : Fin 52, (z * s) 19 j = zs 19 j := by
  decide +kernel

private theorem zs_row_20 : ∀ j : Fin 52, (z * s) 20 j = zs 20 j := by
  decide +kernel

private theorem zs_row_21 : ∀ j : Fin 52, (z * s) 21 j = zs 21 j := by
  decide +kernel

private theorem zs_row_22 : ∀ j : Fin 52, (z * s) 22 j = zs 22 j := by
  decide +kernel

private theorem zs_row_23 : ∀ j : Fin 52, (z * s) 23 j = zs 23 j := by
  decide +kernel

private theorem zs_row_24 : ∀ j : Fin 52, (z * s) 24 j = zs 24 j := by
  decide +kernel

private theorem zs_row_25 : ∀ j : Fin 52, (z * s) 25 j = zs 25 j := by
  decide +kernel

private theorem zs_row_26 : ∀ j : Fin 52, (z * s) 26 j = zs 26 j := by
  decide +kernel

private theorem zs_row_27 : ∀ j : Fin 52, (z * s) 27 j = zs 27 j := by
  decide +kernel

private theorem zs_row_28 : ∀ j : Fin 52, (z * s) 28 j = zs 28 j := by
  decide +kernel

private theorem zs_row_29 : ∀ j : Fin 52, (z * s) 29 j = zs 29 j := by
  decide +kernel

private theorem zs_row_30 : ∀ j : Fin 52, (z * s) 30 j = zs 30 j := by
  decide +kernel

private theorem zs_row_31 : ∀ j : Fin 52, (z * s) 31 j = zs 31 j := by
  decide +kernel

private theorem zs_row_32 : ∀ j : Fin 52, (z * s) 32 j = zs 32 j := by
  decide +kernel

private theorem zs_row_33 : ∀ j : Fin 52, (z * s) 33 j = zs 33 j := by
  decide +kernel

private theorem zs_row_34 : ∀ j : Fin 52, (z * s) 34 j = zs 34 j := by
  decide +kernel

private theorem zs_row_35 : ∀ j : Fin 52, (z * s) 35 j = zs 35 j := by
  decide +kernel

private theorem zs_row_36 : ∀ j : Fin 52, (z * s) 36 j = zs 36 j := by
  decide +kernel

private theorem zs_row_37 : ∀ j : Fin 52, (z * s) 37 j = zs 37 j := by
  decide +kernel

private theorem zs_row_38 : ∀ j : Fin 52, (z * s) 38 j = zs 38 j := by
  decide +kernel

private theorem zs_row_39 : ∀ j : Fin 52, (z * s) 39 j = zs 39 j := by
  decide +kernel

private theorem zs_row_40 : ∀ j : Fin 52, (z * s) 40 j = zs 40 j := by
  decide +kernel

private theorem zs_row_41 : ∀ j : Fin 52, (z * s) 41 j = zs 41 j := by
  decide +kernel

private theorem zs_row_42 : ∀ j : Fin 52, (z * s) 42 j = zs 42 j := by
  decide +kernel

private theorem zs_row_43 : ∀ j : Fin 52, (z * s) 43 j = zs 43 j := by
  decide +kernel

private theorem zs_row_44 : ∀ j : Fin 52, (z * s) 44 j = zs 44 j := by
  decide +kernel

private theorem zs_row_45 : ∀ j : Fin 52, (z * s) 45 j = zs 45 j := by
  decide +kernel

private theorem zs_row_46 : ∀ j : Fin 52, (z * s) 46 j = zs 46 j := by
  decide +kernel

private theorem zs_row_47 : ∀ j : Fin 52, (z * s) 47 j = zs 47 j := by
  decide +kernel

private theorem zs_row_48 : ∀ j : Fin 52, (z * s) 48 j = zs 48 j := by
  decide +kernel

private theorem zs_row_49 : ∀ j : Fin 52, (z * s) 49 j = zs 49 j := by
  decide +kernel

private theorem zs_row_50 : ∀ j : Fin 52, (z * s) 50 j = zs 50 j := by
  decide +kernel

private theorem zs_row_51 : ∀ j : Fin 52, (z * s) 51 j = zs 51 j := by
  decide +kernel

theorem zs_eq :
    (z * s) =
      zs := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact zs_row_0 j
  · exact zs_row_1 j
  · exact zs_row_2 j
  · exact zs_row_3 j
  · exact zs_row_4 j
  · exact zs_row_5 j
  · exact zs_row_6 j
  · exact zs_row_7 j
  · exact zs_row_8 j
  · exact zs_row_9 j
  · exact zs_row_10 j
  · exact zs_row_11 j
  · exact zs_row_12 j
  · exact zs_row_13 j
  · exact zs_row_14 j
  · exact zs_row_15 j
  · exact zs_row_16 j
  · exact zs_row_17 j
  · exact zs_row_18 j
  · exact zs_row_19 j
  · exact zs_row_20 j
  · exact zs_row_21 j
  · exact zs_row_22 j
  · exact zs_row_23 j
  · exact zs_row_24 j
  · exact zs_row_25 j
  · exact zs_row_26 j
  · exact zs_row_27 j
  · exact zs_row_28 j
  · exact zs_row_29 j
  · exact zs_row_30 j
  · exact zs_row_31 j
  · exact zs_row_32 j
  · exact zs_row_33 j
  · exact zs_row_34 j
  · exact zs_row_35 j
  · exact zs_row_36 j
  · exact zs_row_37 j
  · exact zs_row_38 j
  · exact zs_row_39 j
  · exact zs_row_40 j
  · exact zs_row_41 j
  · exact zs_row_42 j
  · exact zs_row_43 j
  · exact zs_row_44 j
  · exact zs_row_45 j
  · exact zs_row_46 j
  · exact zs_row_47 j
  · exact zs_row_48 j
  · exact zs_row_49 j
  · exact zs_row_50 j
  · exact zs_row_51 j

private theorem g_row_0 : ∀ j : Fin 52, (sᴴ * zs) 0 j = g 0 j := by
  decide +kernel

private theorem g_row_1 : ∀ j : Fin 52, (sᴴ * zs) 1 j = g 1 j := by
  decide +kernel

private theorem g_row_2 : ∀ j : Fin 52, (sᴴ * zs) 2 j = g 2 j := by
  decide +kernel

private theorem g_row_3 : ∀ j : Fin 52, (sᴴ * zs) 3 j = g 3 j := by
  decide +kernel

private theorem g_row_4 : ∀ j : Fin 52, (sᴴ * zs) 4 j = g 4 j := by
  decide +kernel

private theorem g_row_5 : ∀ j : Fin 52, (sᴴ * zs) 5 j = g 5 j := by
  decide +kernel

private theorem g_row_6 : ∀ j : Fin 52, (sᴴ * zs) 6 j = g 6 j := by
  decide +kernel

private theorem g_row_7 : ∀ j : Fin 52, (sᴴ * zs) 7 j = g 7 j := by
  decide +kernel

private theorem g_row_8 : ∀ j : Fin 52, (sᴴ * zs) 8 j = g 8 j := by
  decide +kernel

private theorem g_row_9 : ∀ j : Fin 52, (sᴴ * zs) 9 j = g 9 j := by
  decide +kernel

private theorem g_row_10 : ∀ j : Fin 52, (sᴴ * zs) 10 j = g 10 j := by
  decide +kernel

private theorem g_row_11 : ∀ j : Fin 52, (sᴴ * zs) 11 j = g 11 j := by
  decide +kernel

private theorem g_row_12 : ∀ j : Fin 52, (sᴴ * zs) 12 j = g 12 j := by
  decide +kernel

private theorem g_row_13 : ∀ j : Fin 52, (sᴴ * zs) 13 j = g 13 j := by
  decide +kernel

private theorem g_row_14 : ∀ j : Fin 52, (sᴴ * zs) 14 j = g 14 j := by
  decide +kernel

private theorem g_row_15 : ∀ j : Fin 52, (sᴴ * zs) 15 j = g 15 j := by
  decide +kernel

private theorem g_row_16 : ∀ j : Fin 52, (sᴴ * zs) 16 j = g 16 j := by
  decide +kernel

private theorem g_row_17 : ∀ j : Fin 52, (sᴴ * zs) 17 j = g 17 j := by
  decide +kernel

private theorem g_row_18 : ∀ j : Fin 52, (sᴴ * zs) 18 j = g 18 j := by
  decide +kernel

private theorem g_row_19 : ∀ j : Fin 52, (sᴴ * zs) 19 j = g 19 j := by
  decide +kernel

private theorem g_row_20 : ∀ j : Fin 52, (sᴴ * zs) 20 j = g 20 j := by
  decide +kernel

private theorem g_row_21 : ∀ j : Fin 52, (sᴴ * zs) 21 j = g 21 j := by
  decide +kernel

private theorem g_row_22 : ∀ j : Fin 52, (sᴴ * zs) 22 j = g 22 j := by
  decide +kernel

private theorem g_row_23 : ∀ j : Fin 52, (sᴴ * zs) 23 j = g 23 j := by
  decide +kernel

private theorem g_row_24 : ∀ j : Fin 52, (sᴴ * zs) 24 j = g 24 j := by
  decide +kernel

private theorem g_row_25 : ∀ j : Fin 52, (sᴴ * zs) 25 j = g 25 j := by
  decide +kernel

private theorem g_row_26 : ∀ j : Fin 52, (sᴴ * zs) 26 j = g 26 j := by
  decide +kernel

private theorem g_row_27 : ∀ j : Fin 52, (sᴴ * zs) 27 j = g 27 j := by
  decide +kernel

private theorem g_row_28 : ∀ j : Fin 52, (sᴴ * zs) 28 j = g 28 j := by
  decide +kernel

private theorem g_row_29 : ∀ j : Fin 52, (sᴴ * zs) 29 j = g 29 j := by
  decide +kernel

private theorem g_row_30 : ∀ j : Fin 52, (sᴴ * zs) 30 j = g 30 j := by
  decide +kernel

private theorem g_row_31 : ∀ j : Fin 52, (sᴴ * zs) 31 j = g 31 j := by
  decide +kernel

private theorem g_row_32 : ∀ j : Fin 52, (sᴴ * zs) 32 j = g 32 j := by
  decide +kernel

private theorem g_row_33 : ∀ j : Fin 52, (sᴴ * zs) 33 j = g 33 j := by
  decide +kernel

private theorem g_row_34 : ∀ j : Fin 52, (sᴴ * zs) 34 j = g 34 j := by
  decide +kernel

private theorem g_row_35 : ∀ j : Fin 52, (sᴴ * zs) 35 j = g 35 j := by
  decide +kernel

private theorem g_row_36 : ∀ j : Fin 52, (sᴴ * zs) 36 j = g 36 j := by
  decide +kernel

private theorem g_row_37 : ∀ j : Fin 52, (sᴴ * zs) 37 j = g 37 j := by
  decide +kernel

private theorem g_row_38 : ∀ j : Fin 52, (sᴴ * zs) 38 j = g 38 j := by
  decide +kernel

private theorem g_row_39 : ∀ j : Fin 52, (sᴴ * zs) 39 j = g 39 j := by
  decide +kernel

private theorem g_row_40 : ∀ j : Fin 52, (sᴴ * zs) 40 j = g 40 j := by
  decide +kernel

private theorem g_row_41 : ∀ j : Fin 52, (sᴴ * zs) 41 j = g 41 j := by
  decide +kernel

private theorem g_row_42 : ∀ j : Fin 52, (sᴴ * zs) 42 j = g 42 j := by
  decide +kernel

private theorem g_row_43 : ∀ j : Fin 52, (sᴴ * zs) 43 j = g 43 j := by
  decide +kernel

private theorem g_row_44 : ∀ j : Fin 52, (sᴴ * zs) 44 j = g 44 j := by
  decide +kernel

private theorem g_row_45 : ∀ j : Fin 52, (sᴴ * zs) 45 j = g 45 j := by
  decide +kernel

private theorem g_row_46 : ∀ j : Fin 52, (sᴴ * zs) 46 j = g 46 j := by
  decide +kernel

private theorem g_row_47 : ∀ j : Fin 52, (sᴴ * zs) 47 j = g 47 j := by
  decide +kernel

private theorem g_row_48 : ∀ j : Fin 52, (sᴴ * zs) 48 j = g 48 j := by
  decide +kernel

private theorem g_row_49 : ∀ j : Fin 52, (sᴴ * zs) 49 j = g 49 j := by
  decide +kernel

private theorem g_row_50 : ∀ j : Fin 52, (sᴴ * zs) 50 j = g 50 j := by
  decide +kernel

private theorem g_row_51 : ∀ j : Fin 52, (sᴴ * zs) 51 j = g 51 j := by
  decide +kernel

theorem g_eq :
    (sᴴ * zs) =
      g := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact g_row_0 j
  · exact g_row_1 j
  · exact g_row_2 j
  · exact g_row_3 j
  · exact g_row_4 j
  · exact g_row_5 j
  · exact g_row_6 j
  · exact g_row_7 j
  · exact g_row_8 j
  · exact g_row_9 j
  · exact g_row_10 j
  · exact g_row_11 j
  · exact g_row_12 j
  · exact g_row_13 j
  · exact g_row_14 j
  · exact g_row_15 j
  · exact g_row_16 j
  · exact g_row_17 j
  · exact g_row_18 j
  · exact g_row_19 j
  · exact g_row_20 j
  · exact g_row_21 j
  · exact g_row_22 j
  · exact g_row_23 j
  · exact g_row_24 j
  · exact g_row_25 j
  · exact g_row_26 j
  · exact g_row_27 j
  · exact g_row_28 j
  · exact g_row_29 j
  · exact g_row_30 j
  · exact g_row_31 j
  · exact g_row_32 j
  · exact g_row_33 j
  · exact g_row_34 j
  · exact g_row_35 j
  · exact g_row_36 j
  · exact g_row_37 j
  · exact g_row_38 j
  · exact g_row_39 j
  · exact g_row_40 j
  · exact g_row_41 j
  · exact g_row_42 j
  · exact g_row_43 j
  · exact g_row_44 j
  · exact g_row_45 j
  · exact g_row_46 j
  · exact g_row_47 j
  · exact g_row_48 j
  · exact g_row_49 j
  · exact g_row_50 j
  · exact g_row_51 j

theorem g_hermitian : g.IsHermitian := by
  have h : ∀ i j : Fin 52, star (g j i) = g i j := by
    intro i
    fin_cases i <;> decide +kernel
  exact Matrix.ext h

theorem g_dominance : ∀ i, ∑ j ∈ Finset.univ.erase i,
    (|(g i j).re| + 2 * |(g i j).im|) < (g i i).re := by
  decide +kernel

theorem z_posDef : (complexMatrix z).PosDef := by
  have hg : sᴴ * z * s = g := by rw [Matrix.mul_assoc, zs_eq, g_eq]
  apply posDef_of_congruence _ (complexMatrix s)
  rw [← complexMatrix_conjTranspose, ← complexMatrix_mul, ← complexMatrix_mul, hg]
  exact posDef_of_integer_dominance g g_hermitian g_dominance

end Proof.RigidityCertificate.Positivity0
