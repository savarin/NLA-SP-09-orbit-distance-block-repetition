/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module
public import Proof.LowerGramData9
/-! The continuous homogeneous quadratic Schur form, with real scaling. -/
@[expose] public section
namespace Proof.LowerHomogeneous
open Matrix LowerTangent LowerSchurFamily LowerSchurGeometry
open scoped Topology Matrix.Norms.L2Operator
noncomputable def form (X L N : Big 6) : Big 6 :=
  LowerSchurGeometry.quadratic 6 (L + N + commutator X)
    ((X * N - N * X) + (1 / 2 : ℂ) • (X * commutator X - commutator X * X))

theorem continuous_form : Continuous (fun p : Big 6 × Big 6 × Big 6 => form p.1 p.2.1 p.2.2) := by
  unfold form LowerSchurGeometry.quadratic LowerSchurGeometry.linear
  fun_prop

theorem scaled (a : ℝ) (X L N : Big 6) :
    form (a • X) (a • L) (a • N) = a ^ 2 • form X L N := by
  simp only [form,LowerSchurGeometry.quadratic,LowerSchurGeometry.linear,map_smul,
    ← smul_add,smul_mul_assoc,mul_smul_comm,smul_smul,conjTranspose_smul,star_trivial,
    ← smul_sub,← pow_two,smul_comm (1 / 2 : ℂ) (a ^ 2 : ℝ),
    smul_comm (13 / 23 : ℂ) (a ^ 2 : ℝ)]

theorem quad_eq (t : ℝ) (Y : Fin 3 → Small 6) (X : Big 6) :
    quad t Y X = form X (LowerBridge.left t Y) (LowerBridge.right t Y) := rfl

theorem normalized (t : ℝ) (X L N : Big 6) :
    (t ^ 4)⁻¹ • form X L N = form ((t ^ 2)⁻¹ • X) ((t ^ 2)⁻¹ • L) ((t ^ 2)⁻¹ • N) := by
  rw [scaled]
  congr 1
  simp only [← inv_pow,← pow_mul]
end Proof.LowerHomogeneous
