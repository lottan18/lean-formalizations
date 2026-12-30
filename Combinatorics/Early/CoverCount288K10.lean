import Early.CoverTally

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `of_split` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem row_288_10_0 :
    tally 288 10 [false] = (0,0) := by decide +kernel

private theorem row_288_10_0001 :
    tally 288 10 [false,false,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_01001 :
    tally 288 10 [false,true,false,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_11001 :
    tally 288 10 [true,true,false,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_1001 :
    tally 288 10 [true,false,false,true] = (0,0) :=
  of_split row_288_10_01001 row_288_10_11001

private theorem row_288_10_001 :
    tally 288 10 [false,false,true] = (0,0) :=
  of_split row_288_10_0001 row_288_10_1001

private theorem row_288_10_00101 :
    tally 288 10 [false,false,true,false,true] = (2,4) := by decide +kernel

private theorem row_288_10_00010101 :
    tally 288 10 [false,false,false,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_010010101 :
    tally 288 10 [false,true,false,false,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_110010101 :
    tally 288 10 [true,true,false,false,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_10010101 :
    tally 288 10 [true,false,false,true,false,true,false,true] = (0,0) :=
  of_split row_288_10_010010101 row_288_10_110010101

private theorem row_288_10_0010101 :
    tally 288 10 [false,false,true,false,true,false,true] = (0,0) :=
  of_split row_288_10_00010101 row_288_10_10010101

private theorem row_288_10_001010101 :
    tally 288 10 [false,false,true,false,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_101010101 :
    tally 288 10 [true,false,true,false,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_01010101 :
    tally 288 10 [false,true,false,true,false,true,false,true] = (0,0) :=
  of_split row_288_10_001010101 row_288_10_101010101

private theorem row_288_10_011010101 :
    tally 288 10 [false,true,true,false,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_111010101 :
    tally 288 10 [true,true,true,false,true,false,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_11010101 :
    tally 288 10 [true,true,false,true,false,true,false,true] = (0,0) :=
  of_split row_288_10_011010101 row_288_10_111010101

private theorem row_288_10_1010101 :
    tally 288 10 [true,false,true,false,true,false,true] = (0,0) :=
  of_split row_288_10_01010101 row_288_10_11010101

private theorem row_288_10_010101 :
    tally 288 10 [false,true,false,true,false,true] = (0,0) :=
  of_split row_288_10_0010101 row_288_10_1010101

private theorem row_288_10_00110101 :
    tally 288 10 [false,false,true,true,false,true,false,true] = (3,6) := by decide +kernel

private theorem row_288_10_010110101 :
    tally 288 10 [false,true,false,true,true,false,true,false,true] = (18,36) := by decide +kernel

private theorem row_288_10_0110110101 :
    tally 288 10 [false,true,true,false,true,true,false,true,false,true] = (4,8) := by decide +kernel

private theorem row_288_10_1110110101 :
    tally 288 10 [true,true,true,false,true,true,false,true,false,true] = (6,12) := by decide +kernel

private theorem row_288_10_110110101 :
    tally 288 10 [true,true,false,true,true,false,true,false,true] = (10,20) :=
  of_split row_288_10_0110110101 row_288_10_1110110101

private theorem row_288_10_10110101 :
    tally 288 10 [true,false,true,true,false,true,false,true] = (28,56) :=
  of_split row_288_10_010110101 row_288_10_110110101

private theorem row_288_10_0110101 :
    tally 288 10 [false,true,true,false,true,false,true] = (31,62) :=
  of_split row_288_10_00110101 row_288_10_10110101

private theorem row_288_10_001110101 :
    tally 288 10 [false,false,true,true,true,false,true,false,true] = (13,26) := by decide +kernel

private theorem row_288_10_0101110101 :
    tally 288 10 [false,true,false,true,true,true,false,true,false,true] = (2,4) := by decide +kernel

private theorem row_288_10_1101110101 :
    tally 288 10 [true,true,false,true,true,true,false,true,false,true] = (5,10) := by decide +kernel

private theorem row_288_10_101110101 :
    tally 288 10 [true,false,true,true,true,false,true,false,true] = (7,14) :=
  of_split row_288_10_0101110101 row_288_10_1101110101

private theorem row_288_10_01110101 :
    tally 288 10 [false,true,true,true,false,true,false,true] = (20,40) :=
  of_split row_288_10_001110101 row_288_10_101110101

private theorem row_288_10_0011110101 :
    tally 288 10 [false,false,true,true,true,true,false,true,false,true] = (12,24) := by decide +kernel

private theorem row_288_10_1011110101 :
    tally 288 10 [true,false,true,true,true,true,false,true,false,true] = (6,12) := by decide +kernel

private theorem row_288_10_011110101 :
    tally 288 10 [false,true,true,true,true,false,true,false,true] = (18,36) :=
  of_split row_288_10_0011110101 row_288_10_1011110101

private theorem row_288_10_0111110101 :
    tally 288 10 [false,true,true,true,true,true,false,true,false,true] = (6,12) := by decide +kernel

private theorem row_288_10_1111110101 :
    tally 288 10 [true,true,true,true,true,true,false,true,false,true] = (2,4) := by decide +kernel

private theorem row_288_10_111110101 :
    tally 288 10 [true,true,true,true,true,false,true,false,true] = (8,16) :=
  of_split row_288_10_0111110101 row_288_10_1111110101

private theorem row_288_10_11110101 :
    tally 288 10 [true,true,true,true,false,true,false,true] = (26,52) :=
  of_split row_288_10_011110101 row_288_10_111110101

private theorem row_288_10_1110101 :
    tally 288 10 [true,true,true,false,true,false,true] = (46,92) :=
  of_split row_288_10_01110101 row_288_10_11110101

private theorem row_288_10_110101 :
    tally 288 10 [true,true,false,true,false,true] = (77,154) :=
  of_split row_288_10_0110101 row_288_10_1110101

private theorem row_288_10_10101 :
    tally 288 10 [true,false,true,false,true] = (77,154) :=
  of_split row_288_10_010101 row_288_10_110101

private theorem row_288_10_0101 :
    tally 288 10 [false,true,false,true] = (79,158) :=
  of_split row_288_10_00101 row_288_10_10101

private theorem row_288_10_0001101 :
    tally 288 10 [false,false,false,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_001001101 :
    tally 288 10 [false,false,true,false,false,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_101001101 :
    tally 288 10 [true,false,true,false,false,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_01001101 :
    tally 288 10 [false,true,false,false,true,true,false,true] = (0,0) :=
  of_split row_288_10_001001101 row_288_10_101001101

private theorem row_288_10_011001101 :
    tally 288 10 [false,true,true,false,false,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_111001101 :
    tally 288 10 [true,true,true,false,false,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_11001101 :
    tally 288 10 [true,true,false,false,true,true,false,true] = (0,0) :=
  of_split row_288_10_011001101 row_288_10_111001101

private theorem row_288_10_1001101 :
    tally 288 10 [true,false,false,true,true,false,true] = (0,0) :=
  of_split row_288_10_01001101 row_288_10_11001101

private theorem row_288_10_001101 :
    tally 288 10 [false,false,true,true,false,true] = (0,0) :=
  of_split row_288_10_0001101 row_288_10_1001101

private theorem row_288_10_0101101 :
    tally 288 10 [false,true,false,true,true,false,true] = (2,4) := by decide +kernel

private theorem row_288_10_001101101 :
    tally 288 10 [false,false,true,true,false,true,true,false,true] = (18,36) := by decide +kernel

private theorem row_288_10_101101101 :
    tally 288 10 [true,false,true,true,false,true,true,false,true] = (11,22) := by decide +kernel

private theorem row_288_10_01101101 :
    tally 288 10 [false,true,true,false,true,true,false,true] = (29,58) :=
  of_split row_288_10_001101101 row_288_10_101101101

private theorem row_288_10_011101101 :
    tally 288 10 [false,true,true,true,false,true,true,false,true] = (9,18) := by decide +kernel

private theorem row_288_10_111101101 :
    tally 288 10 [true,true,true,true,false,true,true,false,true] = (5,10) := by decide +kernel

private theorem row_288_10_11101101 :
    tally 288 10 [true,true,true,false,true,true,false,true] = (14,28) :=
  of_split row_288_10_011101101 row_288_10_111101101

private theorem row_288_10_1101101 :
    tally 288 10 [true,true,false,true,true,false,true] = (43,86) :=
  of_split row_288_10_01101101 row_288_10_11101101

private theorem row_288_10_101101 :
    tally 288 10 [true,false,true,true,false,true] = (45,90) :=
  of_split row_288_10_0101101 row_288_10_1101101

private theorem row_288_10_01101 :
    tally 288 10 [false,true,true,false,true] = (45,90) :=
  of_split row_288_10_001101 row_288_10_101101

private theorem row_288_10_000011101 :
    tally 288 10 [false,false,false,false,true,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_100011101 :
    tally 288 10 [true,false,false,false,true,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_00011101 :
    tally 288 10 [false,false,false,true,true,true,false,true] = (0,0) :=
  of_split row_288_10_000011101 row_288_10_100011101

private theorem row_288_10_010011101 :
    tally 288 10 [false,true,false,false,true,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_110011101 :
    tally 288 10 [true,true,false,false,true,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_10011101 :
    tally 288 10 [true,false,false,true,true,true,false,true] = (0,0) :=
  of_split row_288_10_010011101 row_288_10_110011101

private theorem row_288_10_0011101 :
    tally 288 10 [false,false,true,true,true,false,true] = (0,0) :=
  of_split row_288_10_00011101 row_288_10_10011101

private theorem row_288_10_01011101 :
    tally 288 10 [false,true,false,true,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_11011101 :
    tally 288 10 [true,true,false,true,true,true,false,true] = (0,0) := by decide +kernel

private theorem row_288_10_1011101 :
    tally 288 10 [true,false,true,true,true,false,true] = (0,0) :=
  of_split row_288_10_01011101 row_288_10_11011101

private theorem row_288_10_011101 :
    tally 288 10 [false,true,true,true,false,true] = (0,0) :=
  of_split row_288_10_0011101 row_288_10_1011101

private theorem row_288_10_000111101 :
    tally 288 10 [false,false,false,true,true,true,true,false,true] = (13,26) := by decide +kernel

private theorem row_288_10_100111101 :
    tally 288 10 [true,false,false,true,true,true,true,false,true] = (7,14) := by decide +kernel

private theorem row_288_10_00111101 :
    tally 288 10 [false,false,true,true,true,true,false,true] = (20,40) :=
  of_split row_288_10_000111101 row_288_10_100111101

private theorem row_288_10_010111101 :
    tally 288 10 [false,true,false,true,true,true,true,false,true] = (18,36) := by decide +kernel

private theorem row_288_10_110111101 :
    tally 288 10 [true,true,false,true,true,true,true,false,true] = (8,16) := by decide +kernel

private theorem row_288_10_10111101 :
    tally 288 10 [true,false,true,true,true,true,false,true] = (26,52) :=
  of_split row_288_10_010111101 row_288_10_110111101

private theorem row_288_10_0111101 :
    tally 288 10 [false,true,true,true,true,false,true] = (46,92) :=
  of_split row_288_10_00111101 row_288_10_10111101

private theorem row_288_10_001111101 :
    tally 288 10 [false,false,true,true,true,true,true,false,true] = (12,24) := by decide +kernel

private theorem row_288_10_101111101 :
    tally 288 10 [true,false,true,true,true,true,true,false,true] = (5,10) := by decide +kernel

private theorem row_288_10_01111101 :
    tally 288 10 [false,true,true,true,true,true,false,true] = (17,34) :=
  of_split row_288_10_001111101 row_288_10_101111101

private theorem row_288_10_11111101 :
    tally 288 10 [true,true,true,true,true,true,false,true] = (8,16) := by decide +kernel

private theorem row_288_10_1111101 :
    tally 288 10 [true,true,true,true,true,false,true] = (25,50) :=
  of_split row_288_10_01111101 row_288_10_11111101

private theorem row_288_10_111101 :
    tally 288 10 [true,true,true,true,false,true] = (71,142) :=
  of_split row_288_10_0111101 row_288_10_1111101

private theorem row_288_10_11101 :
    tally 288 10 [true,true,true,false,true] = (71,142) :=
  of_split row_288_10_011101 row_288_10_111101

private theorem row_288_10_1101 :
    tally 288 10 [true,true,false,true] = (116,232) :=
  of_split row_288_10_01101 row_288_10_11101

private theorem row_288_10_101 :
    tally 288 10 [true,false,true] = (195,390) :=
  of_split row_288_10_0101 row_288_10_1101

private theorem row_288_10_01 :
    tally 288 10 [false,true] = (195,390) :=
  of_split row_288_10_001 row_288_10_101

private theorem row_288_10_00011 :
    tally 288 10 [false,false,false,true,true] = (0,0) := by decide +kernel

private theorem row_288_10_10011 :
    tally 288 10 [true,false,false,true,true] = (0,0) := by decide +kernel

private theorem row_288_10_0011 :
    tally 288 10 [false,false,true,true] = (0,0) :=
  of_split row_288_10_00011 row_288_10_10011

private theorem row_288_10_0001011 :
    tally 288 10 [false,false,false,true,false,true,true] = (0,0) := by decide +kernel

private theorem row_288_10_001001011 :
    tally 288 10 [false,false,true,false,false,true,false,true,true] = (9,18) := by decide +kernel

private theorem row_288_10_101001011 :
    tally 288 10 [true,false,true,false,false,true,false,true,true] = (18,36) := by decide +kernel

private theorem row_288_10_01001011 :
    tally 288 10 [false,true,false,false,true,false,true,true] = (27,54) :=
  of_split row_288_10_001001011 row_288_10_101001011

private theorem row_288_10_011001011 :
    tally 288 10 [false,true,true,false,false,true,false,true,true] = (6,12) := by decide +kernel

private theorem row_288_10_111001011 :
    tally 288 10 [true,true,true,false,false,true,false,true,true] = (9,18) := by decide +kernel

private theorem row_288_10_11001011 :
    tally 288 10 [true,true,false,false,true,false,true,true] = (15,30) :=
  of_split row_288_10_011001011 row_288_10_111001011

private theorem row_288_10_1001011 :
    tally 288 10 [true,false,false,true,false,true,true] = (42,84) :=
  of_split row_288_10_01001011 row_288_10_11001011

private theorem row_288_10_001011 :
    tally 288 10 [false,false,true,false,true,true] = (42,84) :=
  of_split row_288_10_0001011 row_288_10_1001011

private theorem row_288_10_00101011 :
    tally 288 10 [false,false,true,false,true,false,true,true] = (12,24) := by decide +kernel

private theorem row_288_10_010101011 :
    tally 288 10 [false,true,false,true,false,true,false,true,true] = (0,0) := by decide +kernel

private theorem row_288_10_0110101011 :
    tally 288 10 [false,true,true,false,true,false,true,false,true,true] = (3,6) := by decide +kernel

private theorem row_288_10_1110101011 :
    tally 288 10 [true,true,true,false,true,false,true,false,true,true] = (3,6) := by decide +kernel

private theorem row_288_10_110101011 :
    tally 288 10 [true,true,false,true,false,true,false,true,true] = (6,12) :=
  of_split row_288_10_0110101011 row_288_10_1110101011

private theorem row_288_10_10101011 :
    tally 288 10 [true,false,true,false,true,false,true,true] = (6,12) :=
  of_split row_288_10_010101011 row_288_10_110101011

private theorem row_288_10_0101011 :
    tally 288 10 [false,true,false,true,false,true,true] = (18,36) :=
  of_split row_288_10_00101011 row_288_10_10101011

private theorem row_288_10_001101011 :
    tally 288 10 [false,false,true,true,false,true,false,true,true] = (18,36) := by decide +kernel

private theorem row_288_10_101101011 :
    tally 288 10 [true,false,true,true,false,true,false,true,true] = (11,22) := by decide +kernel

private theorem row_288_10_01101011 :
    tally 288 10 [false,true,true,false,true,false,true,true] = (29,58) :=
  of_split row_288_10_001101011 row_288_10_101101011

private theorem row_288_10_011101011 :
    tally 288 10 [false,true,true,true,false,true,false,true,true] = (9,18) := by decide +kernel

private theorem row_288_10_111101011 :
    tally 288 10 [true,true,true,true,false,true,false,true,true] = (5,10) := by decide +kernel

private theorem row_288_10_11101011 :
    tally 288 10 [true,true,true,false,true,false,true,true] = (14,28) :=
  of_split row_288_10_011101011 row_288_10_111101011

private theorem row_288_10_1101011 :
    tally 288 10 [true,true,false,true,false,true,true] = (43,86) :=
  of_split row_288_10_01101011 row_288_10_11101011

private theorem row_288_10_101011 :
    tally 288 10 [true,false,true,false,true,true] = (61,122) :=
  of_split row_288_10_0101011 row_288_10_1101011

private theorem row_288_10_01011 :
    tally 288 10 [false,true,false,true,true] = (103,206) :=
  of_split row_288_10_001011 row_288_10_101011

private theorem row_288_10_0011011 :
    tally 288 10 [false,false,true,true,false,true,true] = (0,0) := by decide +kernel

private theorem row_288_10_001011011 :
    tally 288 10 [false,false,true,false,true,true,false,true,true] = (9,18) := by decide +kernel

private theorem row_288_10_101011011 :
    tally 288 10 [true,false,true,false,true,true,false,true,true] = (12,24) := by decide +kernel

private theorem row_288_10_01011011 :
    tally 288 10 [false,true,false,true,true,false,true,true] = (21,42) :=
  of_split row_288_10_001011011 row_288_10_101011011

private theorem row_288_10_011011011 :
    tally 288 10 [false,true,true,false,true,true,false,true,true] = (6,12) := by decide +kernel

private theorem row_288_10_111011011 :
    tally 288 10 [true,true,true,false,true,true,false,true,true] = (6,12) := by decide +kernel

private theorem row_288_10_11011011 :
    tally 288 10 [true,true,false,true,true,false,true,true] = (12,24) :=
  of_split row_288_10_011011011 row_288_10_111011011

private theorem row_288_10_1011011 :
    tally 288 10 [true,false,true,true,false,true,true] = (33,66) :=
  of_split row_288_10_01011011 row_288_10_11011011

private theorem row_288_10_011011 :
    tally 288 10 [false,true,true,false,true,true] = (33,66) :=
  of_split row_288_10_0011011 row_288_10_1011011

private theorem row_288_10_000111011 :
    tally 288 10 [false,false,false,true,true,true,false,true,true] = (0,0) := by decide +kernel

private theorem row_288_10_100111011 :
    tally 288 10 [true,false,false,true,true,true,false,true,true] = (6,12) := by decide +kernel

private theorem row_288_10_00111011 :
    tally 288 10 [false,false,true,true,true,false,true,true] = (6,12) :=
  of_split row_288_10_000111011 row_288_10_100111011

private theorem row_288_10_010111011 :
    tally 288 10 [false,true,false,true,true,true,false,true,true] = (0,0) := by decide +kernel

private theorem row_288_10_110111011 :
    tally 288 10 [true,true,false,true,true,true,false,true,true] = (3,6) := by decide +kernel

private theorem row_288_10_10111011 :
    tally 288 10 [true,false,true,true,true,false,true,true] = (3,6) :=
  of_split row_288_10_010111011 row_288_10_110111011

private theorem row_288_10_0111011 :
    tally 288 10 [false,true,true,true,false,true,true] = (9,18) :=
  of_split row_288_10_00111011 row_288_10_10111011

private theorem row_288_10_001111011 :
    tally 288 10 [false,false,true,true,true,true,false,true,true] = (12,24) := by decide +kernel

private theorem row_288_10_101111011 :
    tally 288 10 [true,false,true,true,true,true,false,true,true] = (5,10) := by decide +kernel

private theorem row_288_10_01111011 :
    tally 288 10 [false,true,true,true,true,false,true,true] = (17,34) :=
  of_split row_288_10_001111011 row_288_10_101111011

private theorem row_288_10_11111011 :
    tally 288 10 [true,true,true,true,true,false,true,true] = (8,16) := by decide +kernel

private theorem row_288_10_1111011 :
    tally 288 10 [true,true,true,true,false,true,true] = (25,50) :=
  of_split row_288_10_01111011 row_288_10_11111011

private theorem row_288_10_111011 :
    tally 288 10 [true,true,true,false,true,true] = (34,68) :=
  of_split row_288_10_0111011 row_288_10_1111011

private theorem row_288_10_11011 :
    tally 288 10 [true,true,false,true,true] = (67,134) :=
  of_split row_288_10_011011 row_288_10_111011

private theorem row_288_10_1011 :
    tally 288 10 [true,false,true,true] = (170,340) :=
  of_split row_288_10_01011 row_288_10_11011

private theorem row_288_10_011 :
    tally 288 10 [false,true,true] = (170,340) :=
  of_split row_288_10_0011 row_288_10_1011

private theorem row_288_10_0000111 :
    tally 288 10 [false,false,false,false,true,true,true] = (0,0) := by decide +kernel

private theorem row_288_10_001000111 :
    tally 288 10 [false,false,true,false,false,false,true,true,true] = (9,18) := by decide +kernel

private theorem row_288_10_101000111 :
    tally 288 10 [true,false,true,false,false,false,true,true,true] = (18,36) := by decide +kernel

private theorem row_288_10_01000111 :
    tally 288 10 [false,true,false,false,false,true,true,true] = (27,54) :=
  of_split row_288_10_001000111 row_288_10_101000111

private theorem row_288_10_011000111 :
    tally 288 10 [false,true,true,false,false,false,true,true,true] = (6,12) := by decide +kernel

private theorem row_288_10_111000111 :
    tally 288 10 [true,true,true,false,false,false,true,true,true] = (9,18) := by decide +kernel

private theorem row_288_10_11000111 :
    tally 288 10 [true,true,false,false,false,true,true,true] = (15,30) :=
  of_split row_288_10_011000111 row_288_10_111000111

private theorem row_288_10_1000111 :
    tally 288 10 [true,false,false,false,true,true,true] = (42,84) :=
  of_split row_288_10_01000111 row_288_10_11000111

private theorem row_288_10_000111 :
    tally 288 10 [false,false,false,true,true,true] = (42,84) :=
  of_split row_288_10_0000111 row_288_10_1000111

private theorem row_288_10_0100111 :
    tally 288 10 [false,true,false,false,true,true,true] = (2,4) := by decide +kernel

private theorem row_288_10_001100111 :
    tally 288 10 [false,false,true,true,false,false,true,true,true] = (18,36) := by decide +kernel

private theorem row_288_10_101100111 :
    tally 288 10 [true,false,true,true,false,false,true,true,true] = (11,22) := by decide +kernel

private theorem row_288_10_01100111 :
    tally 288 10 [false,true,true,false,false,true,true,true] = (29,58) :=
  of_split row_288_10_001100111 row_288_10_101100111

private theorem row_288_10_011100111 :
    tally 288 10 [false,true,true,true,false,false,true,true,true] = (9,18) := by decide +kernel

private theorem row_288_10_111100111 :
    tally 288 10 [true,true,true,true,false,false,true,true,true] = (5,10) := by decide +kernel

private theorem row_288_10_11100111 :
    tally 288 10 [true,true,true,false,false,true,true,true] = (14,28) :=
  of_split row_288_10_011100111 row_288_10_111100111

private theorem row_288_10_1100111 :
    tally 288 10 [true,true,false,false,true,true,true] = (43,86) :=
  of_split row_288_10_01100111 row_288_10_11100111

private theorem row_288_10_100111 :
    tally 288 10 [true,false,false,true,true,true] = (45,90) :=
  of_split row_288_10_0100111 row_288_10_1100111

private theorem row_288_10_00111 :
    tally 288 10 [false,false,true,true,true] = (87,174) :=
  of_split row_288_10_000111 row_288_10_100111

private theorem row_288_10_000010111 :
    tally 288 10 [false,false,false,false,true,false,true,true,true] = (9,18) := by decide +kernel

private theorem row_288_10_100010111 :
    tally 288 10 [true,false,false,false,true,false,true,true,true] = (13,26) := by decide +kernel

private theorem row_288_10_00010111 :
    tally 288 10 [false,false,false,true,false,true,true,true] = (22,44) :=
  of_split row_288_10_000010111 row_288_10_100010111

private theorem row_288_10_010010111 :
    tally 288 10 [false,true,false,false,true,false,true,true,true] = (16,32) := by decide +kernel

private theorem row_288_10_110010111 :
    tally 288 10 [true,true,false,false,true,false,true,true,true] = (18,36) := by decide +kernel

private theorem row_288_10_10010111 :
    tally 288 10 [true,false,false,true,false,true,true,true] = (34,68) :=
  of_split row_288_10_010010111 row_288_10_110010111

private theorem row_288_10_0010111 :
    tally 288 10 [false,false,true,false,true,true,true] = (56,112) :=
  of_split row_288_10_00010111 row_288_10_10010111

private theorem row_288_10_01010111 :
    tally 288 10 [false,true,false,true,false,true,true,true] = (21,42) := by decide +kernel

private theorem row_288_10_11010111 :
    tally 288 10 [true,true,false,true,false,true,true,true] = (12,24) := by decide +kernel

private theorem row_288_10_1010111 :
    tally 288 10 [true,false,true,false,true,true,true] = (33,66) :=
  of_split row_288_10_01010111 row_288_10_11010111

private theorem row_288_10_010111 :
    tally 288 10 [false,true,false,true,true,true] = (89,178) :=
  of_split row_288_10_0010111 row_288_10_1010111

private theorem row_288_10_000110111 :
    tally 288 10 [false,false,false,true,true,false,true,true,true] = (13,26) := by decide +kernel

private theorem row_288_10_100110111 :
    tally 288 10 [true,false,false,true,true,false,true,true,true] = (7,14) := by decide +kernel

private theorem row_288_10_00110111 :
    tally 288 10 [false,false,true,true,false,true,true,true] = (20,40) :=
  of_split row_288_10_000110111 row_288_10_100110111

private theorem row_288_10_010110111 :
    tally 288 10 [false,true,false,true,true,false,true,true,true] = (18,36) := by decide +kernel

private theorem row_288_10_110110111 :
    tally 288 10 [true,true,false,true,true,false,true,true,true] = (8,16) := by decide +kernel

private theorem row_288_10_10110111 :
    tally 288 10 [true,false,true,true,false,true,true,true] = (26,52) :=
  of_split row_288_10_010110111 row_288_10_110110111

private theorem row_288_10_0110111 :
    tally 288 10 [false,true,true,false,true,true,true] = (46,92) :=
  of_split row_288_10_00110111 row_288_10_10110111

private theorem row_288_10_001110111 :
    tally 288 10 [false,false,true,true,true,false,true,true,true] = (12,24) := by decide +kernel

private theorem row_288_10_101110111 :
    tally 288 10 [true,false,true,true,true,false,true,true,true] = (5,10) := by decide +kernel

private theorem row_288_10_01110111 :
    tally 288 10 [false,true,true,true,false,true,true,true] = (17,34) :=
  of_split row_288_10_001110111 row_288_10_101110111

private theorem row_288_10_11110111 :
    tally 288 10 [true,true,true,true,false,true,true,true] = (8,16) := by decide +kernel

private theorem row_288_10_1110111 :
    tally 288 10 [true,true,true,false,true,true,true] = (25,50) :=
  of_split row_288_10_01110111 row_288_10_11110111

private theorem row_288_10_110111 :
    tally 288 10 [true,true,false,true,true,true] = (71,142) :=
  of_split row_288_10_0110111 row_288_10_1110111

private theorem row_288_10_10111 :
    tally 288 10 [true,false,true,true,true] = (160,320) :=
  of_split row_288_10_010111 row_288_10_110111

private theorem row_288_10_0111 :
    tally 288 10 [false,true,true,true] = (247,494) :=
  of_split row_288_10_00111 row_288_10_10111

private theorem row_288_10_000001111 :
    tally 288 10 [false,false,false,false,false,true,true,true,true] = (9,18) := by decide +kernel

private theorem row_288_10_100001111 :
    tally 288 10 [true,false,false,false,false,true,true,true,true] = (18,36) := by decide +kernel

private theorem row_288_10_00001111 :
    tally 288 10 [false,false,false,false,true,true,true,true] = (27,54) :=
  of_split row_288_10_000001111 row_288_10_100001111

private theorem row_288_10_010001111 :
    tally 288 10 [false,true,false,false,false,true,true,true,true] = (6,12) := by decide +kernel

private theorem row_288_10_110001111 :
    tally 288 10 [true,true,false,false,false,true,true,true,true] = (9,18) := by decide +kernel

private theorem row_288_10_10001111 :
    tally 288 10 [true,false,false,false,true,true,true,true] = (15,30) :=
  of_split row_288_10_010001111 row_288_10_110001111

private theorem row_288_10_0001111 :
    tally 288 10 [false,false,false,true,true,true,true] = (42,84) :=
  of_split row_288_10_00001111 row_288_10_10001111

private theorem row_288_10_1001111 :
    tally 288 10 [true,false,false,true,true,true,true] = (0,0) := by decide +kernel

private theorem row_288_10_001111 :
    tally 288 10 [false,false,true,true,true,true] = (42,84) :=
  of_split row_288_10_0001111 row_288_10_1001111

private theorem row_288_10_000101111 :
    tally 288 10 [false,false,false,true,false,true,true,true,true] = (18,36) := by decide +kernel

private theorem row_288_10_100101111 :
    tally 288 10 [true,false,false,true,false,true,true,true,true] = (11,22) := by decide +kernel

private theorem row_288_10_00101111 :
    tally 288 10 [false,false,true,false,true,true,true,true] = (29,58) :=
  of_split row_288_10_000101111 row_288_10_100101111

private theorem row_288_10_010101111 :
    tally 288 10 [false,true,false,true,false,true,true,true,true] = (9,18) := by decide +kernel

private theorem row_288_10_110101111 :
    tally 288 10 [true,true,false,true,false,true,true,true,true] = (5,10) := by decide +kernel

private theorem row_288_10_10101111 :
    tally 288 10 [true,false,true,false,true,true,true,true] = (14,28) :=
  of_split row_288_10_010101111 row_288_10_110101111

private theorem row_288_10_0101111 :
    tally 288 10 [false,true,false,true,true,true,true] = (43,86) :=
  of_split row_288_10_00101111 row_288_10_10101111

private theorem row_288_10_1101111 :
    tally 288 10 [true,true,false,true,true,true,true] = (0,0) := by decide +kernel

private theorem row_288_10_101111 :
    tally 288 10 [true,false,true,true,true,true] = (43,86) :=
  of_split row_288_10_0101111 row_288_10_1101111

private theorem row_288_10_01111 :
    tally 288 10 [false,true,true,true,true] = (85,170) :=
  of_split row_288_10_001111 row_288_10_101111

private theorem row_288_10_00011111 :
    tally 288 10 [false,false,false,true,true,true,true,true] = (21,42) := by decide +kernel

private theorem row_288_10_10011111 :
    tally 288 10 [true,false,false,true,true,true,true,true] = (12,24) := by decide +kernel

private theorem row_288_10_0011111 :
    tally 288 10 [false,false,true,true,true,true,true] = (33,66) :=
  of_split row_288_10_00011111 row_288_10_10011111

private theorem row_288_10_1011111 :
    tally 288 10 [true,false,true,true,true,true,true] = (0,0) := by decide +kernel

private theorem row_288_10_011111 :
    tally 288 10 [false,true,true,true,true,true] = (33,66) :=
  of_split row_288_10_0011111 row_288_10_1011111

private theorem row_288_10_00111111 :
    tally 288 10 [false,false,true,true,true,true,true,true] = (17,34) := by decide +kernel

private theorem row_288_10_10111111 :
    tally 288 10 [true,false,true,true,true,true,true,true] = (8,16) := by decide +kernel

private theorem row_288_10_0111111 :
    tally 288 10 [false,true,true,true,true,true,true] = (25,50) :=
  of_split row_288_10_00111111 row_288_10_10111111

private theorem row_288_10_1111111 :
    tally 288 10 [true,true,true,true,true,true,true] = (0,0) := by decide +kernel

private theorem row_288_10_111111 :
    tally 288 10 [true,true,true,true,true,true] = (25,50) :=
  of_split row_288_10_0111111 row_288_10_1111111

private theorem row_288_10_11111 :
    tally 288 10 [true,true,true,true,true] = (58,116) :=
  of_split row_288_10_011111 row_288_10_111111

private theorem row_288_10_1111 :
    tally 288 10 [true,true,true,true] = (143,286) :=
  of_split row_288_10_01111 row_288_10_11111

private theorem row_288_10_111 :
    tally 288 10 [true,true,true] = (390,780) :=
  of_split row_288_10_0111 row_288_10_1111

private theorem row_288_10_11 :
    tally 288 10 [true,true] = (560,1120) :=
  of_split row_288_10_011 row_288_10_111

private theorem row_288_10_1 :
    tally 288 10 [true] = (755,1510) :=
  of_split row_288_10_01 row_288_10_11

theorem row_288_10 :
    tally 288 10 [] = (755,1510) :=
  of_split row_288_10_0 row_288_10_1

end Early.Cover.Table
