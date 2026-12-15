/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.RigidityTraceData0
-- Build-order dependency: one project compiler at a time on four-worker runners.
import Proof.RigidityKernel

/-! Kernel-checked collection of every trace row in block 0. -/

set_option maxRecDepth 100000

@[expose] public section

namespace Proof.RigidityCertificate.TraceRows0

open RigidityTrace TraceInput

private theorem row_0 : reduce (row0 0) = TraceData0.hint 0 := by
  decide +kernel

private theorem row_1 : reduce (row0 1) = TraceData0.hint 1 := by
  decide +kernel

private theorem row_2 : reduce (row0 2) = TraceData0.hint 2 := by
  decide +kernel

private theorem row_3 : reduce (row0 3) = TraceData0.hint 3 := by
  decide +kernel

private theorem row_4 : reduce (row0 4) = TraceData0.hint 4 := by
  decide +kernel

private theorem row_5 : reduce (row0 5) = TraceData0.hint 5 := by
  decide +kernel

private theorem row_6 : reduce (row0 6) = TraceData0.hint 6 := by
  decide +kernel

private theorem row_7 : reduce (row0 7) = TraceData0.hint 7 := by
  decide +kernel

private theorem row_8 : reduce (row0 8) = TraceData0.hint 8 := by
  decide +kernel

private theorem row_9 : reduce (row0 9) = TraceData0.hint 9 := by
  decide +kernel

private theorem row_10 : reduce (row0 10) = TraceData0.hint 10 := by
  decide +kernel

private theorem row_11 : reduce (row0 11) = TraceData0.hint 11 := by
  decide +kernel

private theorem row_12 : reduce (row0 12) = TraceData0.hint 12 := by
  decide +kernel

private theorem row_13 : reduce (row0 13) = TraceData0.hint 13 := by
  decide +kernel

private theorem row_14 : reduce (row0 14) = TraceData0.hint 14 := by
  decide +kernel

private theorem row_15 : reduce (row0 15) = TraceData0.hint 15 := by
  decide +kernel

private theorem row_16 : reduce (row0 16) = TraceData0.hint 16 := by
  decide +kernel

private theorem row_17 : reduce (row0 17) = TraceData0.hint 17 := by
  decide +kernel

private theorem row_18 : reduce (row0 18) = TraceData0.hint 18 := by
  decide +kernel

private theorem row_19 : reduce (row0 19) = TraceData0.hint 19 := by
  decide +kernel

private theorem row_20 : reduce (row0 20) = TraceData0.hint 20 := by
  decide +kernel

private theorem row_21 : reduce (row0 21) = TraceData0.hint 21 := by
  decide +kernel

private theorem row_22 : reduce (row0 22) = TraceData0.hint 22 := by
  decide +kernel

private theorem row_23 : reduce (row0 23) = TraceData0.hint 23 := by
  decide +kernel

private theorem row_24 : reduce (row0 24) = TraceData0.hint 24 := by
  decide +kernel

private theorem row_25 : reduce (row0 25) = TraceData0.hint 25 := by
  decide +kernel

private theorem row_26 : reduce (row0 26) = TraceData0.hint 26 := by
  decide +kernel

private theorem row_27 : reduce (row0 27) = TraceData0.hint 27 := by
  decide +kernel

private theorem row_28 : reduce (row0 28) = TraceData0.hint 28 := by
  decide +kernel

private theorem row_29 : reduce (row0 29) = TraceData0.hint 29 := by
  decide +kernel

private theorem row_30 : reduce (row0 30) = TraceData0.hint 30 := by
  decide +kernel

private theorem row_31 : reduce (row0 31) = TraceData0.hint 31 := by
  decide +kernel

private theorem row_32 : reduce (row0 32) = TraceData0.hint 32 := by
  decide +kernel

private theorem row_33 : reduce (row0 33) = TraceData0.hint 33 := by
  decide +kernel

private theorem row_34 : reduce (row0 34) = TraceData0.hint 34 := by
  decide +kernel

private theorem row_35 : reduce (row0 35) = TraceData0.hint 35 := by
  decide +kernel

private theorem row_36 : reduce (row0 36) = TraceData0.hint 36 := by
  decide +kernel

private theorem row_37 : reduce (row0 37) = TraceData0.hint 37 := by
  decide +kernel

private theorem row_38 : reduce (row0 38) = TraceData0.hint 38 := by
  decide +kernel

private theorem row_39 : reduce (row0 39) = TraceData0.hint 39 := by
  decide +kernel

private theorem row_40 : reduce (row0 40) = TraceData0.hint 40 := by
  decide +kernel

private theorem row_41 : reduce (row0 41) = TraceData0.hint 41 := by
  decide +kernel

private theorem row_42 : reduce (row0 42) = TraceData0.hint 42 := by
  decide +kernel

private theorem row_43 : reduce (row0 43) = TraceData0.hint 43 := by
  decide +kernel

private theorem row_44 : reduce (row0 44) = TraceData0.hint 44 := by
  decide +kernel

private theorem row_45 : reduce (row0 45) = TraceData0.hint 45 := by
  decide +kernel

private theorem row_46 : reduce (row0 46) = TraceData0.hint 46 := by
  decide +kernel

private theorem row_47 : reduce (row0 47) = TraceData0.hint 47 := by
  decide +kernel

private theorem row_48 : reduce (row0 48) = TraceData0.hint 48 := by
  decide +kernel

private theorem row_49 : reduce (row0 49) = TraceData0.hint 49 := by
  decide +kernel

private theorem row_50 : reduce (row0 50) = TraceData0.hint 50 := by
  decide +kernel

private theorem row_51 : reduce (row0 51) = TraceData0.hint 51 := by
  decide +kernel

private theorem row_52 : reduce (row0 52) = TraceData0.hint 52 := by
  decide +kernel

private theorem row_53 : reduce (row0 53) = TraceData0.hint 53 := by
  decide +kernel

private theorem row_54 : reduce (row0 54) = TraceData0.hint 54 := by
  decide +kernel

private theorem row_55 : reduce (row0 55) = TraceData0.hint 55 := by
  decide +kernel

private theorem row_56 : reduce (row0 56) = TraceData0.hint 56 := by
  decide +kernel

private theorem row_57 : reduce (row0 57) = TraceData0.hint 57 := by
  decide +kernel

private theorem row_58 : reduce (row0 58) = TraceData0.hint 58 := by
  decide +kernel

private theorem row_59 : reduce (row0 59) = TraceData0.hint 59 := by
  decide +kernel

private theorem row_60 : reduce (row0 60) = TraceData0.hint 60 := by
  decide +kernel

theorem rows_eq (i : Fin 61) : reduce (row0 i) = TraceData0.hint i := by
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
  · exact row_29
  · exact row_30
  · exact row_31
  · exact row_32
  · exact row_33
  · exact row_34
  · exact row_35
  · exact row_36
  · exact row_37
  · exact row_38
  · exact row_39
  · exact row_40
  · exact row_41
  · exact row_42
  · exact row_43
  · exact row_44
  · exact row_45
  · exact row_46
  · exact row_47
  · exact row_48
  · exact row_49
  · exact row_50
  · exact row_51
  · exact row_52
  · exact row_53
  · exact row_54
  · exact row_55
  · exact row_56
  · exact row_57
  · exact row_58
  · exact row_59
  · exact row_60

end Proof.RigidityCertificate.TraceRows0
