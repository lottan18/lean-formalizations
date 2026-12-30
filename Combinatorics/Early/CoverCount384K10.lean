import Early.CoverTally

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `of_split` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem row_384_10_0 :
    tally 384 10 [false] = (0,0) := by decide +kernel

private theorem row_384_10_001 :
    tally 384 10 [false,false,true] = (0,0) := by decide +kernel

private theorem row_384_10_00101 :
    tally 384 10 [false,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_384_10_010101 :
    tally 384 10 [false,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_384_10_110101 :
    tally 384 10 [true,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_384_10_10101 :
    tally 384 10 [true,false,true,false,true] = (0,0) :=
  of_split row_384_10_010101 row_384_10_110101

private theorem row_384_10_0101 :
    tally 384 10 [false,true,false,true] = (0,0) :=
  of_split row_384_10_00101 row_384_10_10101

private theorem row_384_10_01101 :
    tally 384 10 [false,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_384_10_011101 :
    tally 384 10 [false,true,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_384_10_111101 :
    tally 384 10 [true,true,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_384_10_11101 :
    tally 384 10 [true,true,true,false,true] = (0,0) :=
  of_split row_384_10_011101 row_384_10_111101

private theorem row_384_10_1101 :
    tally 384 10 [true,true,false,true] = (0,0) :=
  of_split row_384_10_01101 row_384_10_11101

private theorem row_384_10_101 :
    tally 384 10 [true,false,true] = (0,0) :=
  of_split row_384_10_0101 row_384_10_1101

private theorem row_384_10_01 :
    tally 384 10 [false,true] = (0,0) :=
  of_split row_384_10_001 row_384_10_101

private theorem row_384_10_0011 :
    tally 384 10 [false,false,true,true] = (0,0) := by decide +kernel

private theorem row_384_10_01011 :
    tally 384 10 [false,true,false,true,true] = (8,8) := by decide +kernel

private theorem row_384_10_011011 :
    tally 384 10 [false,true,true,false,true,true] = (0,0) := by decide +kernel

private theorem row_384_10_111011 :
    tally 384 10 [true,true,true,false,true,true] = (8,8) := by decide +kernel

private theorem row_384_10_11011 :
    tally 384 10 [true,true,false,true,true] = (8,8) :=
  of_split row_384_10_011011 row_384_10_111011

private theorem row_384_10_1011 :
    tally 384 10 [true,false,true,true] = (16,16) :=
  of_split row_384_10_01011 row_384_10_11011

private theorem row_384_10_011 :
    tally 384 10 [false,true,true] = (16,16) :=
  of_split row_384_10_0011 row_384_10_1011

private theorem row_384_10_00111 :
    tally 384 10 [false,false,true,true,true] = (8,8) := by decide +kernel

private theorem row_384_10_010111 :
    tally 384 10 [false,true,false,true,true,true] = (15,15) := by decide +kernel

private theorem row_384_10_110111 :
    tally 384 10 [true,true,false,true,true,true] = (8,8) := by decide +kernel

private theorem row_384_10_10111 :
    tally 384 10 [true,false,true,true,true] = (23,23) :=
  of_split row_384_10_010111 row_384_10_110111

private theorem row_384_10_0111 :
    tally 384 10 [false,true,true,true] = (31,31) :=
  of_split row_384_10_00111 row_384_10_10111

private theorem row_384_10_01111 :
    tally 384 10 [false,true,true,true,true] = (8,8) := by decide +kernel

private theorem row_384_10_11111 :
    tally 384 10 [true,true,true,true,true] = (8,8) := by decide +kernel

private theorem row_384_10_1111 :
    tally 384 10 [true,true,true,true] = (16,16) :=
  of_split row_384_10_01111 row_384_10_11111

private theorem row_384_10_111 :
    tally 384 10 [true,true,true] = (47,47) :=
  of_split row_384_10_0111 row_384_10_1111

private theorem row_384_10_11 :
    tally 384 10 [true,true] = (63,63) :=
  of_split row_384_10_011 row_384_10_111

private theorem row_384_10_1 :
    tally 384 10 [true] = (63,63) :=
  of_split row_384_10_01 row_384_10_11

theorem row_384_10 :
    tally 384 10 [] = (63,63) :=
  of_split row_384_10_0 row_384_10_1

end Early.Cover.Table
