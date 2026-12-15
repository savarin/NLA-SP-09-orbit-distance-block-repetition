/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityTraceData2
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityTraceRows1

/-! Kernel-checked collection of every trace row in block 2. -/

set_option maxRecDepth 100000

@[expose] public section

namespace Proof.RigidityCertificate.TraceRows2

open RigidityTrace TraceInput

private theorem row_0 : reduce (row2 0) = TraceData2.hint 0 := by
  decide +kernel

private theorem row_1 : reduce (row2 1) = TraceData2.hint 1 := by
  decide +kernel

private theorem row_2 : reduce (row2 2) = TraceData2.hint 2 := by
  decide +kernel

private theorem row_3 : reduce (row2 3) = TraceData2.hint 3 := by
  decide +kernel

private theorem row_4 : reduce (row2 4) = TraceData2.hint 4 := by
  decide +kernel

private theorem row_5 : reduce (row2 5) = TraceData2.hint 5 := by
  decide +kernel

private theorem row_6 : reduce (row2 6) = TraceData2.hint 6 := by
  decide +kernel

private theorem row_7 : reduce (row2 7) = TraceData2.hint 7 := by
  decide +kernel

private theorem row_8 : reduce (row2 8) = TraceData2.hint 8 := by
  decide +kernel

private theorem row_9 : reduce (row2 9) = TraceData2.hint 9 := by
  decide +kernel

private theorem row_10 : reduce (row2 10) = TraceData2.hint 10 := by
  decide +kernel

private theorem row_11 : reduce (row2 11) = TraceData2.hint 11 := by
  decide +kernel

private theorem row_12 : reduce (row2 12) = TraceData2.hint 12 := by
  decide +kernel

private theorem row_13 : reduce (row2 13) = TraceData2.hint 13 := by
  decide +kernel

private theorem row_14 : reduce (row2 14) = TraceData2.hint 14 := by
  decide +kernel

private theorem row_15 : reduce (row2 15) = TraceData2.hint 15 := by
  decide +kernel

private theorem row_16 : reduce (row2 16) = TraceData2.hint 16 := by
  decide +kernel

private theorem row_17 : reduce (row2 17) = TraceData2.hint 17 := by
  decide +kernel

private theorem row_18 : reduce (row2 18) = TraceData2.hint 18 := by
  decide +kernel

private theorem row_19 : reduce (row2 19) = TraceData2.hint 19 := by
  decide +kernel

private theorem row_20 : reduce (row2 20) = TraceData2.hint 20 := by
  decide +kernel

private theorem row_21 : reduce (row2 21) = TraceData2.hint 21 := by
  decide +kernel

private theorem row_22 : reduce (row2 22) = TraceData2.hint 22 := by
  decide +kernel

private theorem row_23 : reduce (row2 23) = TraceData2.hint 23 := by
  decide +kernel

private theorem row_24 : reduce (row2 24) = TraceData2.hint 24 := by
  decide +kernel

private theorem row_25 : reduce (row2 25) = TraceData2.hint 25 := by
  decide +kernel

private theorem row_26 : reduce (row2 26) = TraceData2.hint 26 := by
  decide +kernel

private theorem row_27 : reduce (row2 27) = TraceData2.hint 27 := by
  decide +kernel

private theorem row_28 : reduce (row2 28) = TraceData2.hint 28 := by
  decide +kernel

theorem rows_eq (i : Fin 29) : reduce (row2 i) = TraceData2.hint i := by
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

end Proof.RigidityCertificate.TraceRows2
