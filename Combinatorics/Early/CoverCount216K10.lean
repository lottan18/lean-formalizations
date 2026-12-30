import Early.CoverTally

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `of_split` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem row_216_10_0 :
    tally 216 10 [false] = (0,0) := by decide +kernel

private theorem row_216_10_001 :
    tally 216 10 [false,false,true] = (0,0) := by decide +kernel

private theorem row_216_10_00101 :
    tally 216 10 [false,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_216_10_010101 :
    tally 216 10 [false,true,false,true,false,true] = (9,36) := by decide +kernel

private theorem row_216_10_0110101 :
    tally 216 10 [false,true,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_216_10_01110101 :
    tally 216 10 [false,true,true,true,false,true,false,true] = (8,32) := by decide +kernel

private theorem row_216_10_11110101 :
    tally 216 10 [true,true,true,true,false,true,false,true] = (4,16) := by decide +kernel

private theorem row_216_10_1110101 :
    tally 216 10 [true,true,true,false,true,false,true] = (12,48) :=
  of_split row_216_10_01110101 row_216_10_11110101

private theorem row_216_10_110101 :
    tally 216 10 [true,true,false,true,false,true] = (12,48) :=
  of_split row_216_10_0110101 row_216_10_1110101

private theorem row_216_10_10101 :
    tally 216 10 [true,false,true,false,true] = (21,84) :=
  of_split row_216_10_010101 row_216_10_110101

private theorem row_216_10_0101 :
    tally 216 10 [false,true,false,true] = (21,84) :=
  of_split row_216_10_00101 row_216_10_10101

private theorem row_216_10_001101 :
    tally 216 10 [false,false,true,true,false,true] = (10,40) := by decide +kernel

private theorem row_216_10_0101101 :
    tally 216 10 [false,true,false,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_216_10_01101101 :
    tally 216 10 [false,true,true,false,true,true,false,true] = (10,40) := by decide +kernel

private theorem row_216_10_11101101 :
    tally 216 10 [true,true,true,false,true,true,false,true] = (6,24) := by decide +kernel

private theorem row_216_10_1101101 :
    tally 216 10 [true,true,false,true,true,false,true] = (16,64) :=
  of_split row_216_10_01101101 row_216_10_11101101

private theorem row_216_10_101101 :
    tally 216 10 [true,false,true,true,false,true] = (16,64) :=
  of_split row_216_10_0101101 row_216_10_1101101

private theorem row_216_10_01101 :
    tally 216 10 [false,true,true,false,true] = (26,104) :=
  of_split row_216_10_001101 row_216_10_101101

private theorem row_216_10_0011101 :
    tally 216 10 [false,false,true,true,true,false,true] = (9,36) := by decide +kernel

private theorem row_216_10_1011101 :
    tally 216 10 [true,false,true,true,true,false,true] = (8,32) := by decide +kernel

private theorem row_216_10_011101 :
    tally 216 10 [false,true,true,true,false,true] = (17,68) :=
  of_split row_216_10_0011101 row_216_10_1011101

private theorem row_216_10_0111101 :
    tally 216 10 [false,true,true,true,true,false,true] = (12,48) := by decide +kernel

private theorem row_216_10_1111101 :
    tally 216 10 [true,true,true,true,true,false,true] = (10,40) := by decide +kernel

private theorem row_216_10_111101 :
    tally 216 10 [true,true,true,true,false,true] = (22,88) :=
  of_split row_216_10_0111101 row_216_10_1111101

private theorem row_216_10_11101 :
    tally 216 10 [true,true,true,false,true] = (39,156) :=
  of_split row_216_10_011101 row_216_10_111101

private theorem row_216_10_1101 :
    tally 216 10 [true,true,false,true] = (65,260) :=
  of_split row_216_10_01101 row_216_10_11101

private theorem row_216_10_101 :
    tally 216 10 [true,false,true] = (86,344) :=
  of_split row_216_10_0101 row_216_10_1101

private theorem row_216_10_01 :
    tally 216 10 [false,true] = (86,344) :=
  of_split row_216_10_001 row_216_10_101

private theorem row_216_10_0011 :
    tally 216 10 [false,false,true,true] = (0,0) := by decide +kernel

private theorem row_216_10_001011 :
    tally 216 10 [false,false,true,false,true,true] = (14,56) := by decide +kernel

private theorem row_216_10_0101011 :
    tally 216 10 [false,true,false,true,false,true,true] = (9,36) := by decide +kernel

private theorem row_216_10_1101011 :
    tally 216 10 [true,true,false,true,false,true,true] = (16,64) := by decide +kernel

private theorem row_216_10_101011 :
    tally 216 10 [true,false,true,false,true,true] = (25,100) :=
  of_split row_216_10_0101011 row_216_10_1101011

private theorem row_216_10_01011 :
    tally 216 10 [false,true,false,true,true] = (39,156) :=
  of_split row_216_10_001011 row_216_10_101011

private theorem row_216_10_0011011 :
    tally 216 10 [false,false,true,true,false,true,true] = (1,4) := by decide +kernel

private theorem row_216_10_1011011 :
    tally 216 10 [true,false,true,true,false,true,true] = (11,44) := by decide +kernel

private theorem row_216_10_011011 :
    tally 216 10 [false,true,true,false,true,true] = (12,48) :=
  of_split row_216_10_0011011 row_216_10_1011011

private theorem row_216_10_0111011 :
    tally 216 10 [false,true,true,true,false,true,true] = (7,28) := by decide +kernel

private theorem row_216_10_01111011 :
    tally 216 10 [false,true,true,true,true,false,true,true] = (7,28) := by decide +kernel

private theorem row_216_10_11111011 :
    tally 216 10 [true,true,true,true,true,false,true,true] = (3,12) := by decide +kernel

private theorem row_216_10_1111011 :
    tally 216 10 [true,true,true,true,false,true,true] = (10,40) :=
  of_split row_216_10_01111011 row_216_10_11111011

private theorem row_216_10_111011 :
    tally 216 10 [true,true,true,false,true,true] = (17,68) :=
  of_split row_216_10_0111011 row_216_10_1111011

private theorem row_216_10_11011 :
    tally 216 10 [true,true,false,true,true] = (29,116) :=
  of_split row_216_10_011011 row_216_10_111011

private theorem row_216_10_1011 :
    tally 216 10 [true,false,true,true] = (68,272) :=
  of_split row_216_10_01011 row_216_10_11011

private theorem row_216_10_011 :
    tally 216 10 [false,true,true] = (68,272) :=
  of_split row_216_10_0011 row_216_10_1011

private theorem row_216_10_000111 :
    tally 216 10 [false,false,false,true,true,true] = (14,56) := by decide +kernel

private theorem row_216_10_0100111 :
    tally 216 10 [false,true,false,false,true,true,true] = (0,0) := by decide +kernel

private theorem row_216_10_01100111 :
    tally 216 10 [false,true,true,false,false,true,true,true] = (10,40) := by decide +kernel

private theorem row_216_10_11100111 :
    tally 216 10 [true,true,true,false,false,true,true,true] = (6,24) := by decide +kernel

private theorem row_216_10_1100111 :
    tally 216 10 [true,true,false,false,true,true,true] = (16,64) :=
  of_split row_216_10_01100111 row_216_10_11100111

private theorem row_216_10_100111 :
    tally 216 10 [true,false,false,true,true,true] = (16,64) :=
  of_split row_216_10_0100111 row_216_10_1100111

private theorem row_216_10_00111 :
    tally 216 10 [false,false,true,true,true] = (30,120) :=
  of_split row_216_10_000111 row_216_10_100111

private theorem row_216_10_0010111 :
    tally 216 10 [false,false,true,false,true,true,true] = (12,48) := by decide +kernel

private theorem row_216_10_1010111 :
    tally 216 10 [true,false,true,false,true,true,true] = (11,44) := by decide +kernel

private theorem row_216_10_010111 :
    tally 216 10 [false,true,false,true,true,true] = (23,92) :=
  of_split row_216_10_0010111 row_216_10_1010111

private theorem row_216_10_0110111 :
    tally 216 10 [false,true,true,false,true,true,true] = (12,48) := by decide +kernel

private theorem row_216_10_1110111 :
    tally 216 10 [true,true,true,false,true,true,true] = (10,40) := by decide +kernel

private theorem row_216_10_110111 :
    tally 216 10 [true,true,false,true,true,true] = (22,88) :=
  of_split row_216_10_0110111 row_216_10_1110111

private theorem row_216_10_10111 :
    tally 216 10 [true,false,true,true,true] = (45,180) :=
  of_split row_216_10_010111 row_216_10_110111

private theorem row_216_10_0111 :
    tally 216 10 [false,true,true,true] = (75,300) :=
  of_split row_216_10_00111 row_216_10_10111

private theorem row_216_10_001111 :
    tally 216 10 [false,false,true,true,true,true] = (14,56) := by decide +kernel

private theorem row_216_10_101111 :
    tally 216 10 [true,false,true,true,true,true] = (16,64) := by decide +kernel

private theorem row_216_10_01111 :
    tally 216 10 [false,true,true,true,true] = (30,120) :=
  of_split row_216_10_001111 row_216_10_101111

private theorem row_216_10_011111 :
    tally 216 10 [false,true,true,true,true,true] = (11,44) := by decide +kernel

private theorem row_216_10_111111 :
    tally 216 10 [true,true,true,true,true,true] = (10,40) := by decide +kernel

private theorem row_216_10_11111 :
    tally 216 10 [true,true,true,true,true] = (21,84) :=
  of_split row_216_10_011111 row_216_10_111111

private theorem row_216_10_1111 :
    tally 216 10 [true,true,true,true] = (51,204) :=
  of_split row_216_10_01111 row_216_10_11111

private theorem row_216_10_111 :
    tally 216 10 [true,true,true] = (126,504) :=
  of_split row_216_10_0111 row_216_10_1111

private theorem row_216_10_11 :
    tally 216 10 [true,true] = (194,776) :=
  of_split row_216_10_011 row_216_10_111

private theorem row_216_10_1 :
    tally 216 10 [true] = (280,1120) :=
  of_split row_216_10_01 row_216_10_11

theorem row_216_10 :
    tally 216 10 [] = (280,1120) :=
  of_split row_216_10_0 row_216_10_1

end Early.Cover.Table
