/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

import Proof.RigidityData2
import Proof.RigidityTraceAggregate

/-! Exact negative controls: modified products and trace coefficients are rejected. -/

set_option maxRecDepth 100000

open Proof.RigidityCertificate Proof.RigidityCertificate.Data2 Proof.RigidityTrace
open Matrix

def badZ : Matrix (Fin 26) (Fin 26) Coeff :=
  fun i j => if i = 0 ∧ j = 0 then z i j + 1 else z i j

theorem changed_coefficient_rejected : ¬ ∀ j : Fin 26, (badZ * s) 0 j = zs 0 j := by
  decide +kernel

def badG : Matrix (Fin 26) (Fin 26) Coeff :=
  fun i j => if i = 0 ∧ j = 0 then g i j + 1 else g i j

theorem changed_product_hint_rejected : ¬ ∀ j : Fin 26, (sᴴ * zs) 0 j = badG 0 j := by
  decide +kernel

theorem changed_trace_constant_rejected :
    allZero (gather ((1, []) :: TraceAggregate.hints)) = false := by
  decide +kernel

#print axioms changed_coefficient_rejected
#print axioms changed_product_hint_rejected
#print axioms changed_trace_constant_rejected
