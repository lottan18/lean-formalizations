import Early.CoverTally

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `of_split` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem row_144_9_0 :
    tally 144 9 [false] = (0,0) := by decide +kernel

private theorem row_144_9_001 :
    tally 144 9 [false,false,true] = (0,0) := by decide +kernel

private theorem row_144_9_00101 :
    tally 144 9 [false,false,true,false,true] = (1,2) := by decide +kernel

private theorem row_144_9_010101 :
    tally 144 9 [false,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_144_9_110101 :
    tally 144 9 [true,true,false,true,false,true] = (18,36) := by decide +kernel

private theorem row_144_9_10101 :
    tally 144 9 [true,false,true,false,true] = (18,36) :=
  of_split row_144_9_010101 row_144_9_110101

private theorem row_144_9_0101 :
    tally 144 9 [false,true,false,true] = (19,38) :=
  of_split row_144_9_00101 row_144_9_10101

private theorem row_144_9_01101 :
    tally 144 9 [false,true,true,false,true] = (13,26) := by decide +kernel

private theorem row_144_9_011101 :
    tally 144 9 [false,true,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_144_9_111101 :
    tally 144 9 [true,true,true,true,false,true] = (18,36) := by decide +kernel

private theorem row_144_9_11101 :
    tally 144 9 [true,true,true,false,true] = (18,36) :=
  of_split row_144_9_011101 row_144_9_111101

private theorem row_144_9_1101 :
    tally 144 9 [true,true,false,true] = (31,62) :=
  of_split row_144_9_01101 row_144_9_11101

private theorem row_144_9_101 :
    tally 144 9 [true,false,true] = (50,100) :=
  of_split row_144_9_0101 row_144_9_1101

private theorem row_144_9_01 :
    tally 144 9 [false,true] = (50,100) :=
  of_split row_144_9_001 row_144_9_101

private theorem row_144_9_0011 :
    tally 144 9 [false,false,true,true] = (0,0) := by decide +kernel

private theorem row_144_9_01011 :
    tally 144 9 [false,true,false,true,true] = (27,54) := by decide +kernel

private theorem row_144_9_11011 :
    tally 144 9 [true,true,false,true,true] = (15,30) := by decide +kernel

private theorem row_144_9_1011 :
    tally 144 9 [true,false,true,true] = (42,84) :=
  of_split row_144_9_01011 row_144_9_11011

private theorem row_144_9_011 :
    tally 144 9 [false,true,true] = (42,84) :=
  of_split row_144_9_0011 row_144_9_1011

private theorem row_144_9_00111 :
    tally 144 9 [false,false,true,true,true] = (22,44) := by decide +kernel

private theorem row_144_9_010111 :
    tally 144 9 [false,true,false,true,true,true] = (16,32) := by decide +kernel

private theorem row_144_9_110111 :
    tally 144 9 [true,true,false,true,true,true] = (18,36) := by decide +kernel

private theorem row_144_9_10111 :
    tally 144 9 [true,false,true,true,true] = (34,68) :=
  of_split row_144_9_010111 row_144_9_110111

private theorem row_144_9_0111 :
    tally 144 9 [false,true,true,true] = (56,112) :=
  of_split row_144_9_00111 row_144_9_10111

private theorem row_144_9_01111 :
    tally 144 9 [false,true,true,true,true] = (21,42) := by decide +kernel

private theorem row_144_9_11111 :
    tally 144 9 [true,true,true,true,true] = (12,24) := by decide +kernel

private theorem row_144_9_1111 :
    tally 144 9 [true,true,true,true] = (33,66) :=
  of_split row_144_9_01111 row_144_9_11111

private theorem row_144_9_111 :
    tally 144 9 [true,true,true] = (89,178) :=
  of_split row_144_9_0111 row_144_9_1111

private theorem row_144_9_11 :
    tally 144 9 [true,true] = (131,262) :=
  of_split row_144_9_011 row_144_9_111

private theorem row_144_9_1 :
    tally 144 9 [true] = (181,362) :=
  of_split row_144_9_01 row_144_9_11

theorem row_144_9 :
    tally 144 9 [] = (181,362) :=
  of_split row_144_9_0 row_144_9_1

end Early.Cover.Table
