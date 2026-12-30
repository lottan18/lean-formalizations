import Early.CoverTally

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `of_split` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem row_192_10_0 :
    tally 192 10 [false] = (0,0) := by decide +kernel

private theorem row_192_10_01 :
    tally 192 10 [false,true] = (0,0) := by decide +kernel

private theorem row_192_10_011 :
    tally 192 10 [false,true,true] = (0,0) := by decide +kernel

private theorem row_192_10_111 :
    tally 192 10 [true,true,true] = (0,0) := by decide +kernel

private theorem row_192_10_11 :
    tally 192 10 [true,true] = (0,0) :=
  of_split row_192_10_011 row_192_10_111

private theorem row_192_10_1 :
    tally 192 10 [true] = (0,0) :=
  of_split row_192_10_01 row_192_10_11

theorem row_192_10 :
    tally 192 10 [] = (0,0) :=
  of_split row_192_10_0 row_192_10_1

end Early.Cover.Table
