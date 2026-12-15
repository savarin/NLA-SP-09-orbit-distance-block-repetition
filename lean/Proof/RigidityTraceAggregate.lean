/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityTraceData0
public import Proof.RigidityTraceData1
public import Proof.RigidityTraceData2
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityTraceRows2

/-! The collected trace rows have exactly zero integer coefficients. -/

set_option maxRecDepth 100000

@[expose] public section

namespace Proof.RigidityCertificate.TraceAggregate

open RigidityTrace

def hints : Polynomial :=
  (List.finRange 61).flatMap TraceData0.hint ++
  (List.finRange 29).flatMap TraceData1.hint ++
  (List.finRange 29).flatMap TraceData2.hint

theorem hints_zero : allZero (gather hints) = true := by decide +kernel

end Proof.RigidityCertificate.TraceAggregate
