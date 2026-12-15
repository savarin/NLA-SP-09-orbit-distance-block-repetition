/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityData2
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityPositivity1

/-! Kernel-checked positivity of project-generated coefficient block 2. -/

set_option maxRecDepth 100000

@[expose] public section

namespace Proof.RigidityCertificate.Positivity2

open Matrix Data2
open scoped ComplexOrder

private theorem zs_row_0 : ∀ j : Fin 26, (z * s) 0 j = zs 0 j := by
  decide +kernel

private theorem zs_row_1 : ∀ j : Fin 26, (z * s) 1 j = zs 1 j := by
  decide +kernel

private theorem zs_row_2 : ∀ j : Fin 26, (z * s) 2 j = zs 2 j := by
  decide +kernel

private theorem zs_row_3 : ∀ j : Fin 26, (z * s) 3 j = zs 3 j := by
  decide +kernel

private theorem zs_row_4 : ∀ j : Fin 26, (z * s) 4 j = zs 4 j := by
  decide +kernel

private theorem zs_row_5 : ∀ j : Fin 26, (z * s) 5 j = zs 5 j := by
  decide +kernel

private theorem zs_row_6 : ∀ j : Fin 26, (z * s) 6 j = zs 6 j := by
  decide +kernel

private theorem zs_row_7 : ∀ j : Fin 26, (z * s) 7 j = zs 7 j := by
  decide +kernel

private theorem zs_row_8 : ∀ j : Fin 26, (z * s) 8 j = zs 8 j := by
  decide +kernel

private theorem zs_row_9 : ∀ j : Fin 26, (z * s) 9 j = zs 9 j := by
  decide +kernel

private theorem zs_row_10 : ∀ j : Fin 26, (z * s) 10 j = zs 10 j := by
  decide +kernel

private theorem zs_row_11 : ∀ j : Fin 26, (z * s) 11 j = zs 11 j := by
  decide +kernel

private theorem zs_row_12 : ∀ j : Fin 26, (z * s) 12 j = zs 12 j := by
  decide +kernel

private theorem zs_row_13 : ∀ j : Fin 26, (z * s) 13 j = zs 13 j := by
  decide +kernel

private theorem zs_row_14 : ∀ j : Fin 26, (z * s) 14 j = zs 14 j := by
  decide +kernel

private theorem zs_row_15 : ∀ j : Fin 26, (z * s) 15 j = zs 15 j := by
  decide +kernel

private theorem zs_row_16 : ∀ j : Fin 26, (z * s) 16 j = zs 16 j := by
  decide +kernel

private theorem zs_row_17 : ∀ j : Fin 26, (z * s) 17 j = zs 17 j := by
  decide +kernel

private theorem zs_row_18 : ∀ j : Fin 26, (z * s) 18 j = zs 18 j := by
  decide +kernel

private theorem zs_row_19 : ∀ j : Fin 26, (z * s) 19 j = zs 19 j := by
  decide +kernel

private theorem zs_row_20 : ∀ j : Fin 26, (z * s) 20 j = zs 20 j := by
  decide +kernel

private theorem zs_row_21 : ∀ j : Fin 26, (z * s) 21 j = zs 21 j := by
  decide +kernel

private theorem zs_row_22 : ∀ j : Fin 26, (z * s) 22 j = zs 22 j := by
  decide +kernel

private theorem zs_row_23 : ∀ j : Fin 26, (z * s) 23 j = zs 23 j := by
  decide +kernel

private theorem zs_row_24 : ∀ j : Fin 26, (z * s) 24 j = zs 24 j := by
  decide +kernel

private theorem zs_row_25 : ∀ j : Fin 26, (z * s) 25 j = zs 25 j := by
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

private theorem g_row_0 : ∀ j : Fin 26, (sᴴ * zs) 0 j = g 0 j := by
  decide +kernel

private theorem g_row_1 : ∀ j : Fin 26, (sᴴ * zs) 1 j = g 1 j := by
  decide +kernel

private theorem g_row_2 : ∀ j : Fin 26, (sᴴ * zs) 2 j = g 2 j := by
  decide +kernel

private theorem g_row_3 : ∀ j : Fin 26, (sᴴ * zs) 3 j = g 3 j := by
  decide +kernel

private theorem g_row_4 : ∀ j : Fin 26, (sᴴ * zs) 4 j = g 4 j := by
  decide +kernel

private theorem g_row_5 : ∀ j : Fin 26, (sᴴ * zs) 5 j = g 5 j := by
  decide +kernel

private theorem g_row_6 : ∀ j : Fin 26, (sᴴ * zs) 6 j = g 6 j := by
  decide +kernel

private theorem g_row_7 : ∀ j : Fin 26, (sᴴ * zs) 7 j = g 7 j := by
  decide +kernel

private theorem g_row_8 : ∀ j : Fin 26, (sᴴ * zs) 8 j = g 8 j := by
  decide +kernel

private theorem g_row_9 : ∀ j : Fin 26, (sᴴ * zs) 9 j = g 9 j := by
  decide +kernel

private theorem g_row_10 : ∀ j : Fin 26, (sᴴ * zs) 10 j = g 10 j := by
  decide +kernel

private theorem g_row_11 : ∀ j : Fin 26, (sᴴ * zs) 11 j = g 11 j := by
  decide +kernel

private theorem g_row_12 : ∀ j : Fin 26, (sᴴ * zs) 12 j = g 12 j := by
  decide +kernel

private theorem g_row_13 : ∀ j : Fin 26, (sᴴ * zs) 13 j = g 13 j := by
  decide +kernel

private theorem g_row_14 : ∀ j : Fin 26, (sᴴ * zs) 14 j = g 14 j := by
  decide +kernel

private theorem g_row_15 : ∀ j : Fin 26, (sᴴ * zs) 15 j = g 15 j := by
  decide +kernel

private theorem g_row_16 : ∀ j : Fin 26, (sᴴ * zs) 16 j = g 16 j := by
  decide +kernel

private theorem g_row_17 : ∀ j : Fin 26, (sᴴ * zs) 17 j = g 17 j := by
  decide +kernel

private theorem g_row_18 : ∀ j : Fin 26, (sᴴ * zs) 18 j = g 18 j := by
  decide +kernel

private theorem g_row_19 : ∀ j : Fin 26, (sᴴ * zs) 19 j = g 19 j := by
  decide +kernel

private theorem g_row_20 : ∀ j : Fin 26, (sᴴ * zs) 20 j = g 20 j := by
  decide +kernel

private theorem g_row_21 : ∀ j : Fin 26, (sᴴ * zs) 21 j = g 21 j := by
  decide +kernel

private theorem g_row_22 : ∀ j : Fin 26, (sᴴ * zs) 22 j = g 22 j := by
  decide +kernel

private theorem g_row_23 : ∀ j : Fin 26, (sᴴ * zs) 23 j = g 23 j := by
  decide +kernel

private theorem g_row_24 : ∀ j : Fin 26, (sᴴ * zs) 24 j = g 24 j := by
  decide +kernel

private theorem g_row_25 : ∀ j : Fin 26, (sᴴ * zs) 25 j = g 25 j := by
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

theorem g_hermitian : g.IsHermitian := by
  have h : ∀ i j : Fin 26, star (g j i) = g i j := by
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

end Proof.RigidityCertificate.Positivity2
