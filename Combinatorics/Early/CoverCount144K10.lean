import Early.CoverTally

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `of_split` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem row_144_10_0 :
    tally 144 10 [false] = (0,0) := by decide +kernel

private theorem row_144_10_001 :
    tally 144 10 [false,false,true] = (5,12) := by decide +kernel

private theorem row_144_10_00101 :
    tally 144 10 [false,false,true,false,true] = (2,4) := by decide +kernel

private theorem row_144_10_010101 :
    tally 144 10 [false,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_144_10_110101 :
    tally 144 10 [true,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_144_10_10101 :
    tally 144 10 [true,false,true,false,true] = (0,0) :=
  of_split row_144_10_010101 row_144_10_110101

private theorem row_144_10_0101 :
    tally 144 10 [false,true,false,true] = (2,4) :=
  of_split row_144_10_00101 row_144_10_10101

private theorem row_144_10_01101 :
    tally 144 10 [false,true,true,false,true] = (2,4) := by decide +kernel

private theorem row_144_10_11101 :
    tally 144 10 [true,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_144_10_1101 :
    tally 144 10 [true,true,false,true] = (2,4) :=
  of_split row_144_10_01101 row_144_10_11101

private theorem row_144_10_101 :
    tally 144 10 [true,false,true] = (4,8) :=
  of_split row_144_10_0101 row_144_10_1101

private theorem row_144_10_01 :
    tally 144 10 [false,true] = (9,20) :=
  of_split row_144_10_001 row_144_10_101

private theorem row_144_10_0011 :
    tally 144 10 [false,false,true,true] = (5,12) := by decide +kernel

private theorem row_144_10_01011 :
    tally 144 10 [false,true,false,true,true] = (0,0) := by decide +kernel

private theorem row_144_10_011011 :
    tally 144 10 [false,true,true,false,true,true] = (3,10) := by decide +kernel

private theorem row_144_10_111011 :
    tally 144 10 [true,true,true,false,true,true] = (6,28) := by decide +kernel

private theorem row_144_10_11011 :
    tally 144 10 [true,true,false,true,true] = (9,38) :=
  of_split row_144_10_011011 row_144_10_111011

private theorem row_144_10_1011 :
    tally 144 10 [true,false,true,true] = (9,38) :=
  of_split row_144_10_01011 row_144_10_11011

private theorem row_144_10_011 :
    tally 144 10 [false,true,true] = (14,50) :=
  of_split row_144_10_0011 row_144_10_1011

private theorem row_144_10_00111 :
    tally 144 10 [false,false,true,true,true] = (3,6) := by decide +kernel

private theorem row_144_10_10111 :
    tally 144 10 [true,false,true,true,true] = (0,0) := by decide +kernel

private theorem row_144_10_0111 :
    tally 144 10 [false,true,true,true] = (3,6) :=
  of_split row_144_10_00111 row_144_10_10111

private theorem row_144_10_1111 :
    tally 144 10 [true,true,true,true] = (0,0) := by decide +kernel

private theorem row_144_10_111 :
    tally 144 10 [true,true,true] = (3,6) :=
  of_split row_144_10_0111 row_144_10_1111

private theorem row_144_10_11 :
    tally 144 10 [true,true] = (17,56) :=
  of_split row_144_10_011 row_144_10_111

private theorem row_144_10_1 :
    tally 144 10 [true] = (26,76) :=
  of_split row_144_10_01 row_144_10_11

theorem row_144_10 :
    tally 144 10 [] = (26,76) :=
  of_split row_144_10_0 row_144_10_1

end Early.Cover.Table
