/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.UpperExpansion

/-! The rank-two face and perturbation directions of paper Sections 3 and 4. -/

@[expose] public section

namespace Proof.UpperGeometry

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable abbrev q2 : ℂ := (Real.sqrt 2 : ℝ)
noncomputable abbrev q5 : ℂ := (Real.sqrt 5 : ℝ)

noncomputable def D : Matrix (Fin 3) (Fin 3) ℂ := refA - refRᴴ * (-refA) * refR
noncomputable def C : Matrix (Fin 3) (Fin 3) ℂ := D - refA

/-- The paper's E, expressed in the original orthonormal coordinates. -/
noncomputable def E : Matrix (Fin 3) (Fin 3) ℂ := (1 / 92 : ℂ) •
  !![82, -q2 * q5 * (1 + iSqrt3), q5 * (12 + 2 * iSqrt3);
    -q2 * q5 * (1 - iSqrt3), 88, q2 * (9 - 5 * iSqrt3);
    q5 * (12 - 2 * iSqrt3), q2 * (9 + 5 * iSqrt3), 14]

noncomputable def F : Matrix (Fin 3) (Fin 3) ℂ := 1 - E
noncomputable def vProjection : Matrix (Fin 3) (Fin 3) ℂ := (1 / 2 : ℂ) • (1 - refR)
noncomputable def rho : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 28 : ℂ) • ((23 : ℂ) • E - (18 : ℂ) • vProjection)

noncomputable def h (M : Matrix (Fin 3) (Fin 3) ℂ) := Dᴴ * M + Mᴴ * D
noncomputable def linear (X : Matrix (Fin 3) (Fin 3) ℂ) := E * h (X * C - C * X) * E

theorem root_pow_reduce (z d : ℂ) (hz : z ^ 2 = d) (n : ℕ) :
    z ^ n = d ^ (n / 2) * z ^ (n % 2) := by
  rw [← hz, ← pow_mul, ← pow_add, Nat.div_add_mod]

macro "upper_roots" : tactic => `(tactic| (
  have h2 := ofReal_sqrt_sq 2 (by norm_num)
  have h3 := ofReal_sqrt_sq 3 (by norm_num)
  have h5 := ofReal_sqrt_sq 5 (by norm_num)
  push_cast at h2 h3 h5
  have h2_3 := root_pow_reduce _ _ h2 3
  have h2_4 := root_pow_reduce _ _ h2 4
  have h2_5 := root_pow_reduce _ _ h2 5
  have h2_6 := root_pow_reduce _ _ h2 6
  have h2_7 := root_pow_reduce _ _ h2 7
  have h2_8 := root_pow_reduce _ _ h2 8
  norm_num at h2_3 h2_4 h2_5 h2_6 h2_7 h2_8
  have h3_3 := root_pow_reduce _ _ h3 3
  have h3_4 := root_pow_reduce _ _ h3 4
  have h3_5 := root_pow_reduce _ _ h3 5
  have h3_6 := root_pow_reduce _ _ h3 6
  have h3_7 := root_pow_reduce _ _ h3 7
  have h3_8 := root_pow_reduce _ _ h3 8
  norm_num at h3_3 h3_4 h3_5 h3_6 h3_7 h3_8
  have h5_3 := root_pow_reduce _ _ h5 3
  have h5_4 := root_pow_reduce _ _ h5 4
  have h5_5 := root_pow_reduce _ _ h5 5
  have h5_6 := root_pow_reduce _ _ h5 6
  have h5_7 := root_pow_reduce _ _ h5 7
  have h5_8 := root_pow_reduce _ _ h5 8
  norm_num at h5_3 h5_4 h5_5 h5_6 h5_7 h5_8
  have hI_3 := root_pow_reduce _ _ Complex.I_sq 3
  have hI_4 := root_pow_reduce _ _ Complex.I_sq 4
  have hI_5 := root_pow_reduce _ _ Complex.I_sq 5
  have hI_6 := root_pow_reduce _ _ Complex.I_sq 6
  have hI_7 := root_pow_reduce _ _ Complex.I_sq 7
  have hI_8 := root_pow_reduce _ _ Complex.I_sq 8
  norm_num at hI_3 hI_4 hI_5 hI_6 hI_7 hI_8
  ring_nf <;>
    (try simp only [h2, h3, h5,
      h2_3, h2_4, h2_5, h2_6, h2_7, h2_8,
      h3_3, h3_4, h3_5, h3_6, h3_7, h3_8,
      h5_3, h5_4, h5_5, h5_6, h5_7, h5_8,
      hI_3, hI_4, hI_5, hI_6, hI_7, hI_8,
      Complex.I_sq, map_ofNat]) <;> norm_num <;> ring_nf))

theorem E_star : Eᴴ = E := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E, q2, q5, iSqrt3, conjTranspose_apply] <;> ring

theorem E_idempotent : E * E = E := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E, q2, q5, iSqrt3, Matrix.mul_apply, Fin.sum_univ_three] <;> upper_roots

theorem E_trace : E.trace = 2 := by
  norm_num [E, Matrix.trace, Fin.sum_univ_three]

theorem reference_gram : Dᴴ * D = (27 / 13 : ℂ) • E + (4 / 13 : ℂ) • F := by
  rw [D, refD_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E, F, q2, q5, iSqrt3, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply] <;> upper_roots

theorem vProjection_star : vProjectionᴴ = vProjection := by
  rw [vProjection, refR_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjTranspose_apply]

theorem E_vProjection : E * vProjection = vProjection := by
  rw [vProjection, refR_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E, q2, q5, iSqrt3, Matrix.mul_apply, Fin.sum_univ_three] <;> upper_roots

theorem rho_star : rhoᴴ = rho := by
  simp [rho, E_star, vProjection_star]

theorem rho_trace : rho.trace = 1 := by
  rw [rho, trace_smul, trace_sub, trace_smul, trace_smul, E_trace]
  norm_num [vProjection, refR_eq, Matrix.trace, Fin.sum_univ_three]

end Proof.UpperGeometry
