import Early.CoverTally

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `of_split` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem row_120_10_0 :
    tally 120 10 [false] = (0,0) := by decide +kernel

private theorem row_120_10_001 :
    tally 120 10 [false,false,true] = (0,0) := by decide +kernel

private theorem row_120_10_000101 :
    tally 120 10 [false,false,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_120_10_0100101 :
    tally 120 10 [false,true,false,false,true,false,true] = (5,30) := by decide +kernel

private theorem row_120_10_1100101 :
    tally 120 10 [true,true,false,false,true,false,true] = (10,60) := by decide +kernel

private theorem row_120_10_100101 :
    tally 120 10 [true,false,false,true,false,true] = (15,90) :=
  of_split row_120_10_0100101 row_120_10_1100101

private theorem row_120_10_00101 :
    tally 120 10 [false,false,true,false,true] = (15,90) :=
  of_split row_120_10_000101 row_120_10_100101

private theorem row_120_10_010101 :
    tally 120 10 [false,true,false,true,false,true] = (18,108) := by decide +kernel

private theorem row_120_10_0110101 :
    tally 120 10 [false,true,true,false,true,false,true] = (10,60) := by decide +kernel

private theorem row_120_10_1110101 :
    tally 120 10 [true,true,true,false,true,false,true] = (19,114) := by decide +kernel

private theorem row_120_10_110101 :
    tally 120 10 [true,true,false,true,false,true] = (29,174) :=
  of_split row_120_10_0110101 row_120_10_1110101

private theorem row_120_10_10101 :
    tally 120 10 [true,false,true,false,true] = (47,282) :=
  of_split row_120_10_010101 row_120_10_110101

private theorem row_120_10_0101 :
    tally 120 10 [false,true,false,true] = (62,372) :=
  of_split row_120_10_00101 row_120_10_10101

private theorem row_120_10_001101 :
    tally 120 10 [false,false,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_120_10_0101101 :
    tally 120 10 [false,true,false,true,true,false,true] = (15,90) := by decide +kernel

private theorem row_120_10_01101101 :
    tally 120 10 [false,true,true,false,true,true,false,true] = (10,60) := by decide +kernel

private theorem row_120_10_11101101 :
    tally 120 10 [true,true,true,false,true,true,false,true] = (26,156) := by decide +kernel

private theorem row_120_10_1101101 :
    tally 120 10 [true,true,false,true,true,false,true] = (36,216) :=
  of_split row_120_10_01101101 row_120_10_11101101

private theorem row_120_10_101101 :
    tally 120 10 [true,false,true,true,false,true] = (51,306) :=
  of_split row_120_10_0101101 row_120_10_1101101

private theorem row_120_10_01101 :
    tally 120 10 [false,true,true,false,true] = (51,306) :=
  of_split row_120_10_001101 row_120_10_101101

private theorem row_120_10_0011101 :
    tally 120 10 [false,false,true,true,true,false,true] = (18,108) := by decide +kernel

private theorem row_120_10_1011101 :
    tally 120 10 [true,false,true,true,true,false,true] = (22,132) := by decide +kernel

private theorem row_120_10_011101 :
    tally 120 10 [false,true,true,true,false,true] = (40,240) :=
  of_split row_120_10_0011101 row_120_10_1011101

private theorem row_120_10_0111101 :
    tally 120 10 [false,true,true,true,true,false,true] = (29,174) := by decide +kernel

private theorem row_120_10_01111101 :
    tally 120 10 [false,true,true,true,true,true,false,true] = (26,156) := by decide +kernel

private theorem row_120_10_11111101 :
    tally 120 10 [true,true,true,true,true,true,false,true] = (16,96) := by decide +kernel

private theorem row_120_10_1111101 :
    tally 120 10 [true,true,true,true,true,false,true] = (42,252) :=
  of_split row_120_10_01111101 row_120_10_11111101

private theorem row_120_10_111101 :
    tally 120 10 [true,true,true,true,false,true] = (71,426) :=
  of_split row_120_10_0111101 row_120_10_1111101

private theorem row_120_10_11101 :
    tally 120 10 [true,true,true,false,true] = (111,666) :=
  of_split row_120_10_011101 row_120_10_111101

private theorem row_120_10_1101 :
    tally 120 10 [true,true,false,true] = (162,972) :=
  of_split row_120_10_01101 row_120_10_11101

private theorem row_120_10_101 :
    tally 120 10 [true,false,true] = (224,1344) :=
  of_split row_120_10_0101 row_120_10_1101

private theorem row_120_10_01 :
    tally 120 10 [false,true] = (224,1344) :=
  of_split row_120_10_001 row_120_10_101

private theorem row_120_10_00011 :
    tally 120 10 [false,false,false,true,true] = (0,0) := by decide +kernel

private theorem row_120_10_010011 :
    tally 120 10 [false,true,false,false,true,true] = (25,150) := by decide +kernel

private theorem row_120_10_110011 :
    tally 120 10 [true,true,false,false,true,true] = (21,126) := by decide +kernel

private theorem row_120_10_10011 :
    tally 120 10 [true,false,false,true,true] = (46,276) :=
  of_split row_120_10_010011 row_120_10_110011

private theorem row_120_10_0011 :
    tally 120 10 [false,false,true,true] = (46,276) :=
  of_split row_120_10_00011 row_120_10_10011

private theorem row_120_10_01011 :
    tally 120 10 [false,true,false,true,true] = (0,0) := by decide +kernel

private theorem row_120_10_0011011 :
    tally 120 10 [false,false,true,true,false,true,true] = (18,108) := by decide +kernel

private theorem row_120_10_1011011 :
    tally 120 10 [true,false,true,true,false,true,true] = (28,168) := by decide +kernel

private theorem row_120_10_011011 :
    tally 120 10 [false,true,true,false,true,true] = (46,276) :=
  of_split row_120_10_0011011 row_120_10_1011011

private theorem row_120_10_0111011 :
    tally 120 10 [false,true,true,true,false,true,true] = (15,90) := by decide +kernel

private theorem row_120_10_01111011 :
    tally 120 10 [false,true,true,true,true,false,true,true] = (8,48) := by decide +kernel

private theorem row_120_10_11111011 :
    tally 120 10 [true,true,true,true,true,false,true,true] = (16,96) := by decide +kernel

private theorem row_120_10_1111011 :
    tally 120 10 [true,true,true,true,false,true,true] = (24,144) :=
  of_split row_120_10_01111011 row_120_10_11111011

private theorem row_120_10_111011 :
    tally 120 10 [true,true,true,false,true,true] = (39,234) :=
  of_split row_120_10_0111011 row_120_10_1111011

private theorem row_120_10_11011 :
    tally 120 10 [true,true,false,true,true] = (85,510) :=
  of_split row_120_10_011011 row_120_10_111011

private theorem row_120_10_1011 :
    tally 120 10 [true,false,true,true] = (85,510) :=
  of_split row_120_10_01011 row_120_10_11011

private theorem row_120_10_011 :
    tally 120 10 [false,true,true] = (131,786) :=
  of_split row_120_10_0011 row_120_10_1011

private theorem row_120_10_000111 :
    tally 120 10 [false,false,false,true,true,true] = (25,150) := by decide +kernel

private theorem row_120_10_0100111 :
    tally 120 10 [false,true,false,false,true,true,true] = (12,72) := by decide +kernel

private theorem row_120_10_1100111 :
    tally 120 10 [true,true,false,false,true,true,true] = (29,174) := by decide +kernel

private theorem row_120_10_100111 :
    tally 120 10 [true,false,false,true,true,true] = (41,246) :=
  of_split row_120_10_0100111 row_120_10_1100111

private theorem row_120_10_00111 :
    tally 120 10 [false,false,true,true,true] = (66,396) :=
  of_split row_120_10_000111 row_120_10_100111

private theorem row_120_10_10111 :
    tally 120 10 [true,false,true,true,true] = (45,270) := by decide +kernel

private theorem row_120_10_0111 :
    tally 120 10 [false,true,true,true] = (111,666) :=
  of_split row_120_10_00111 row_120_10_10111

private theorem row_120_10_0001111 :
    tally 120 10 [false,false,false,true,true,true,true] = (18,108) := by decide +kernel

private theorem row_120_10_1001111 :
    tally 120 10 [true,false,false,true,true,true,true] = (22,132) := by decide +kernel

private theorem row_120_10_001111 :
    tally 120 10 [false,false,true,true,true,true] = (40,240) :=
  of_split row_120_10_0001111 row_120_10_1001111

private theorem row_120_10_0101111 :
    tally 120 10 [false,true,false,true,true,true,true] = (29,174) := by decide +kernel

private theorem row_120_10_01101111 :
    tally 120 10 [false,true,true,false,true,true,true,true] = (26,156) := by decide +kernel

private theorem row_120_10_11101111 :
    tally 120 10 [true,true,true,false,true,true,true,true] = (16,96) := by decide +kernel

private theorem row_120_10_1101111 :
    tally 120 10 [true,true,false,true,true,true,true] = (42,252) :=
  of_split row_120_10_01101111 row_120_10_11101111

private theorem row_120_10_101111 :
    tally 120 10 [true,false,true,true,true,true] = (71,426) :=
  of_split row_120_10_0101111 row_120_10_1101111

private theorem row_120_10_01111 :
    tally 120 10 [false,true,true,true,true] = (111,666) :=
  of_split row_120_10_001111 row_120_10_101111

private theorem row_120_10_011111 :
    tally 120 10 [false,true,true,true,true,true] = (40,240) := by decide +kernel

private theorem row_120_10_111111 :
    tally 120 10 [true,true,true,true,true,true] = (30,180) := by decide +kernel

private theorem row_120_10_11111 :
    tally 120 10 [true,true,true,true,true] = (70,420) :=
  of_split row_120_10_011111 row_120_10_111111

private theorem row_120_10_1111 :
    tally 120 10 [true,true,true,true] = (181,1086) :=
  of_split row_120_10_01111 row_120_10_11111

private theorem row_120_10_111 :
    tally 120 10 [true,true,true] = (292,1752) :=
  of_split row_120_10_0111 row_120_10_1111

private theorem row_120_10_11 :
    tally 120 10 [true,true] = (423,2538) :=
  of_split row_120_10_011 row_120_10_111

private theorem row_120_10_1 :
    tally 120 10 [true] = (647,3882) :=
  of_split row_120_10_01 row_120_10_11

theorem row_120_10 :
    tally 120 10 [] = (647,3882) :=
  of_split row_120_10_0 row_120_10_1

end Early.Cover.Table
