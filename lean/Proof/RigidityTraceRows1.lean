/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityTraceData1
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityTraceRows0

/-! Kernel-checked collection of every trace row in block 1. -/

set_option maxRecDepth 100000

@[expose] public section

namespace Proof.RigidityCertificate.TraceRows1

open RigidityTrace TraceInput

private theorem row_0 : reduce (row1 0) = TraceData1.hint 0 := by
  decide +kernel

private theorem row_1 : reduce (row1 1) = TraceData1.hint 1 := by
  decide +kernel

private theorem row_2 : reduce (row1 2) = TraceData1.hint 2 := by
  decide +kernel

private theorem row_3 : reduce (row1 3) = TraceData1.hint 3 := by
  decide +kernel

private theorem row_4 : reduce (row1 4) = TraceData1.hint 4 := by
  decide +kernel

private theorem row_5 : reduce (row1 5) = TraceData1.hint 5 := by
  decide +kernel

private theorem row_6 : reduce (row1 6) = TraceData1.hint 6 := by
  decide +kernel

private theorem row_7 : reduce (row1 7) = TraceData1.hint 7 := by
  decide +kernel

private theorem row_8 : reduce (row1 8) = TraceData1.hint 8 := by
  decide +kernel

private theorem row_9 : reduce (row1 9) = TraceData1.hint 9 := by
  decide +kernel

private theorem row_10 : reduce (row1 10) = TraceData1.hint 10 := by
  decide +kernel

private theorem row_11 : reduce (row1 11) = TraceData1.hint 11 := by
  decide +kernel

private theorem row_12 : reduce (row1 12) = TraceData1.hint 12 := by
  decide +kernel

private theorem row_13 : reduce (row1 13) = TraceData1.hint 13 := by
  decide +kernel

private theorem row_14 : reduce (row1 14) = TraceData1.hint 14 := by
  decide +kernel

private theorem row_15 : reduce (row1 15) = TraceData1.hint 15 := by
  decide +kernel

private theorem row_16 : reduce (row1 16) = TraceData1.hint 16 := by
  decide +kernel

private theorem row_17 : reduce (row1 17) = TraceData1.hint 17 := by
  decide +kernel

private theorem row_18 : reduce (row1 18) = TraceData1.hint 18 := by
  decide +kernel

private theorem row_19 : reduce (row1 19) = TraceData1.hint 19 := by
  decide +kernel

private theorem row_20 : reduce (row1 20) = TraceData1.hint 20 := by
  decide +kernel

private theorem row_21 : reduce (row1 21) = TraceData1.hint 21 := by
  decide +kernel

private theorem row_22 : reduce (row1 22) = TraceData1.hint 22 := by
  decide +kernel

private theorem row_23 : reduce (row1 23) = TraceData1.hint 23 := by
  decide +kernel

private theorem row_24 : reduce (row1 24) = TraceData1.hint 24 := by
  decide +kernel

private theorem row_25 : reduce (row1 25) = TraceData1.hint 25 := by
  decide +kernel

private theorem row_26 : reduce (row1 26) = TraceData1.hint 26 := by
  decide +kernel

private theorem row_27 : reduce (row1 27) = TraceData1.hint 27 := by
  decide +kernel

private theorem row_28 : reduce (row1 28) = TraceData1.hint 28 := by
  decide +kernel

theorem rows_eq (i : Fin 29) : reduce (row1 i) = TraceData1.hint i := by
  fin_cases i
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_28

end Proof.RigidityCertificate.TraceRows1
