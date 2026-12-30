import Early.CoverTally

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `of_split` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem row_192_9_0 :
    tally 192 9 [false] = (0,0) := by decide +kernel

private theorem row_192_9_001 :
    tally 192 9 [false,false,true] = (0,0) := by decide +kernel

private theorem row_192_9_101 :
    tally 192 9 [true,false,true] = (0,0) := by decide +kernel

private theorem row_192_9_01 :
    tally 192 9 [false,true] = (0,0) :=
  of_split row_192_9_001 row_192_9_101

private theorem row_192_9_011 :
    tally 192 9 [false,true,true] = (8,8) := by decide +kernel

private theorem row_192_9_111 :
    tally 192 9 [true,true,true] = (23,23) := by decide +kernel

private theorem row_192_9_11 :
    tally 192 9 [true,true] = (31,31) :=
  of_split row_192_9_011 row_192_9_111

private theorem row_192_9_1 :
    tally 192 9 [true] = (31,31) :=
  of_split row_192_9_01 row_192_9_11

theorem row_192_9 :
    tally 192 9 [] = (31,31) :=
  of_split row_192_9_0 row_192_9_1

end Early.Cover.Table
