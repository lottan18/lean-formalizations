import Early.CoverProfile

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `split_data` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem data_288_10_0 :
    record 288 10 [false] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_0001 :
    record 288 10 [false,false,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_01001 :
    record 288 10 [false,true,false,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_11001 :
    record 288 10 [true,true,false,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_1001 :
    record 288 10 [true,false,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_01001 data_288_10_11001

private theorem data_288_10_001 :
    record 288 10 [false,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_0001 data_288_10_1001

private theorem data_288_10_00101 :
    record 288 10 [false,false,true,false,true] = ((2,4),bits [2],bits [96]) := by decide +kernel

private theorem data_288_10_00010101 :
    record 288 10 [false,false,false,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_010010101 :
    record 288 10 [false,true,false,false,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_110010101 :
    record 288 10 [true,true,false,false,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_10010101 :
    record 288 10 [true,false,false,true,false,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_010010101 data_288_10_110010101

private theorem data_288_10_0010101 :
    record 288 10 [false,false,true,false,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_00010101 data_288_10_10010101

private theorem data_288_10_001010101 :
    record 288 10 [false,false,true,false,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_101010101 :
    record 288 10 [true,false,true,false,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_01010101 :
    record 288 10 [false,true,false,true,false,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_001010101 data_288_10_101010101

private theorem data_288_10_011010101 :
    record 288 10 [false,true,true,false,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_111010101 :
    record 288 10 [true,true,true,false,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_11010101 :
    record 288 10 [true,true,false,true,false,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_011010101 data_288_10_111010101

private theorem data_288_10_1010101 :
    record 288 10 [true,false,true,false,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_01010101 data_288_10_11010101

private theorem data_288_10_010101 :
    record 288 10 [false,true,false,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_0010101 data_288_10_1010101

private theorem data_288_10_00110101 :
    record 288 10 [false,false,true,true,false,true,false,true] = ((3,6),bits [2],bits [96]) := by decide +kernel

private theorem data_288_10_010110101 :
    record 288 10 [false,true,false,true,true,false,true,false,true] = ((18,36),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_0110110101 :
    record 288 10 [false,true,true,false,true,true,false,true,false,true] = ((4,8),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_1110110101 :
    record 288 10 [true,true,true,false,true,true,false,true,false,true] = ((6,12),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_110110101 :
    record 288 10 [true,true,false,true,true,false,true,false,true] = ((10,20),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0110110101 data_288_10_1110110101

private theorem data_288_10_10110101 :
    record 288 10 [true,false,true,true,false,true,false,true] = ((28,56),bits [2],bits [96,144,288]) :=
  split_data data_288_10_010110101 data_288_10_110110101

private theorem data_288_10_0110101 :
    record 288 10 [false,true,true,false,true,false,true] = ((31,62),bits [2],bits [96,144,288]) :=
  split_data data_288_10_00110101 data_288_10_10110101

private theorem data_288_10_001110101 :
    record 288 10 [false,false,true,true,true,false,true,false,true] = ((13,26),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_0101110101 :
    record 288 10 [false,true,false,true,true,true,false,true,false,true] = ((2,4),bits [2],bits [96]) := by decide +kernel

private theorem data_288_10_1101110101 :
    record 288 10 [true,true,false,true,true,true,false,true,false,true] = ((5,10),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_101110101 :
    record 288 10 [true,false,true,true,true,false,true,false,true] = ((7,14),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0101110101 data_288_10_1101110101

private theorem data_288_10_01110101 :
    record 288 10 [false,true,true,true,false,true,false,true] = ((20,40),bits [2],bits [96,144,288]) :=
  split_data data_288_10_001110101 data_288_10_101110101

private theorem data_288_10_0011110101 :
    record 288 10 [false,false,true,true,true,true,false,true,false,true] = ((12,24),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_1011110101 :
    record 288 10 [true,false,true,true,true,true,false,true,false,true] = ((6,12),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_011110101 :
    record 288 10 [false,true,true,true,true,false,true,false,true] = ((18,36),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0011110101 data_288_10_1011110101

private theorem data_288_10_0111110101 :
    record 288 10 [false,true,true,true,true,true,false,true,false,true] = ((6,12),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_1111110101 :
    record 288 10 [true,true,true,true,true,true,false,true,false,true] = ((2,4),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_111110101 :
    record 288 10 [true,true,true,true,true,false,true,false,true] = ((8,16),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0111110101 data_288_10_1111110101

private theorem data_288_10_11110101 :
    record 288 10 [true,true,true,true,false,true,false,true] = ((26,52),bits [2],bits [96,144,288]) :=
  split_data data_288_10_011110101 data_288_10_111110101

private theorem data_288_10_1110101 :
    record 288 10 [true,true,true,false,true,false,true] = ((46,92),bits [2],bits [96,144,288]) :=
  split_data data_288_10_01110101 data_288_10_11110101

private theorem data_288_10_110101 :
    record 288 10 [true,true,false,true,false,true] = ((77,154),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0110101 data_288_10_1110101

private theorem data_288_10_10101 :
    record 288 10 [true,false,true,false,true] = ((77,154),bits [2],bits [96,144,288]) :=
  split_data data_288_10_010101 data_288_10_110101

private theorem data_288_10_0101 :
    record 288 10 [false,true,false,true] = ((79,158),bits [2],bits [96,144,288]) :=
  split_data data_288_10_00101 data_288_10_10101

private theorem data_288_10_0001101 :
    record 288 10 [false,false,false,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_001001101 :
    record 288 10 [false,false,true,false,false,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_101001101 :
    record 288 10 [true,false,true,false,false,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_01001101 :
    record 288 10 [false,true,false,false,true,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_001001101 data_288_10_101001101

private theorem data_288_10_011001101 :
    record 288 10 [false,true,true,false,false,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_111001101 :
    record 288 10 [true,true,true,false,false,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_11001101 :
    record 288 10 [true,true,false,false,true,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_011001101 data_288_10_111001101

private theorem data_288_10_1001101 :
    record 288 10 [true,false,false,true,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_01001101 data_288_10_11001101

private theorem data_288_10_001101 :
    record 288 10 [false,false,true,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_0001101 data_288_10_1001101

private theorem data_288_10_0101101 :
    record 288 10 [false,true,false,true,true,false,true] = ((2,4),bits [2],bits [96]) := by decide +kernel

private theorem data_288_10_001101101 :
    record 288 10 [false,false,true,true,false,true,true,false,true] = ((18,36),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_101101101 :
    record 288 10 [true,false,true,true,false,true,true,false,true] = ((11,22),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_01101101 :
    record 288 10 [false,true,true,false,true,true,false,true] = ((29,58),bits [2],bits [96,144,288]) :=
  split_data data_288_10_001101101 data_288_10_101101101

private theorem data_288_10_011101101 :
    record 288 10 [false,true,true,true,false,true,true,false,true] = ((9,18),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_111101101 :
    record 288 10 [true,true,true,true,false,true,true,false,true] = ((5,10),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_11101101 :
    record 288 10 [true,true,true,false,true,true,false,true] = ((14,28),bits [2],bits [96,288]) :=
  split_data data_288_10_011101101 data_288_10_111101101

private theorem data_288_10_1101101 :
    record 288 10 [true,true,false,true,true,false,true] = ((43,86),bits [2],bits [96,144,288]) :=
  split_data data_288_10_01101101 data_288_10_11101101

private theorem data_288_10_101101 :
    record 288 10 [true,false,true,true,false,true] = ((45,90),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0101101 data_288_10_1101101

private theorem data_288_10_01101 :
    record 288 10 [false,true,true,false,true] = ((45,90),bits [2],bits [96,144,288]) :=
  split_data data_288_10_001101 data_288_10_101101

private theorem data_288_10_000011101 :
    record 288 10 [false,false,false,false,true,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_100011101 :
    record 288 10 [true,false,false,false,true,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_00011101 :
    record 288 10 [false,false,false,true,true,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_000011101 data_288_10_100011101

private theorem data_288_10_010011101 :
    record 288 10 [false,true,false,false,true,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_110011101 :
    record 288 10 [true,true,false,false,true,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_10011101 :
    record 288 10 [true,false,false,true,true,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_010011101 data_288_10_110011101

private theorem data_288_10_0011101 :
    record 288 10 [false,false,true,true,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_00011101 data_288_10_10011101

private theorem data_288_10_01011101 :
    record 288 10 [false,true,false,true,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_11011101 :
    record 288 10 [true,true,false,true,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_1011101 :
    record 288 10 [true,false,true,true,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_01011101 data_288_10_11011101

private theorem data_288_10_011101 :
    record 288 10 [false,true,true,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_0011101 data_288_10_1011101

private theorem data_288_10_000111101 :
    record 288 10 [false,false,false,true,true,true,true,false,true] = ((13,26),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_100111101 :
    record 288 10 [true,false,false,true,true,true,true,false,true] = ((7,14),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_00111101 :
    record 288 10 [false,false,true,true,true,true,false,true] = ((20,40),bits [2],bits [96,144,288]) :=
  split_data data_288_10_000111101 data_288_10_100111101

private theorem data_288_10_010111101 :
    record 288 10 [false,true,false,true,true,true,true,false,true] = ((18,36),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_110111101 :
    record 288 10 [true,true,false,true,true,true,true,false,true] = ((8,16),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_10111101 :
    record 288 10 [true,false,true,true,true,true,false,true] = ((26,52),bits [2],bits [96,144,288]) :=
  split_data data_288_10_010111101 data_288_10_110111101

private theorem data_288_10_0111101 :
    record 288 10 [false,true,true,true,true,false,true] = ((46,92),bits [2],bits [96,144,288]) :=
  split_data data_288_10_00111101 data_288_10_10111101

private theorem data_288_10_001111101 :
    record 288 10 [false,false,true,true,true,true,true,false,true] = ((12,24),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_101111101 :
    record 288 10 [true,false,true,true,true,true,true,false,true] = ((5,10),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_01111101 :
    record 288 10 [false,true,true,true,true,true,false,true] = ((17,34),bits [2],bits [144,288]) :=
  split_data data_288_10_001111101 data_288_10_101111101

private theorem data_288_10_11111101 :
    record 288 10 [true,true,true,true,true,true,false,true] = ((8,16),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_1111101 :
    record 288 10 [true,true,true,true,true,false,true] = ((25,50),bits [2],bits [144,288]) :=
  split_data data_288_10_01111101 data_288_10_11111101

private theorem data_288_10_111101 :
    record 288 10 [true,true,true,true,false,true] = ((71,142),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0111101 data_288_10_1111101

private theorem data_288_10_11101 :
    record 288 10 [true,true,true,false,true] = ((71,142),bits [2],bits [96,144,288]) :=
  split_data data_288_10_011101 data_288_10_111101

private theorem data_288_10_1101 :
    record 288 10 [true,true,false,true] = ((116,232),bits [2],bits [96,144,288]) :=
  split_data data_288_10_01101 data_288_10_11101

private theorem data_288_10_101 :
    record 288 10 [true,false,true] = ((195,390),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0101 data_288_10_1101

private theorem data_288_10_01 :
    record 288 10 [false,true] = ((195,390),bits [2],bits [96,144,288]) :=
  split_data data_288_10_001 data_288_10_101

private theorem data_288_10_00011 :
    record 288 10 [false,false,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_10011 :
    record 288 10 [true,false,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_0011 :
    record 288 10 [false,false,true,true] = ((0,0),bits [],bits []) :=
  split_data data_288_10_00011 data_288_10_10011

private theorem data_288_10_0001011 :
    record 288 10 [false,false,false,true,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_001001011 :
    record 288 10 [false,false,true,false,false,true,false,true,true] = ((9,18),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_101001011 :
    record 288 10 [true,false,true,false,false,true,false,true,true] = ((18,36),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_01001011 :
    record 288 10 [false,true,false,false,true,false,true,true] = ((27,54),bits [2],bits [96,144,288]) :=
  split_data data_288_10_001001011 data_288_10_101001011

private theorem data_288_10_011001011 :
    record 288 10 [false,true,true,false,false,true,false,true,true] = ((6,12),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_111001011 :
    record 288 10 [true,true,true,false,false,true,false,true,true] = ((9,18),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_11001011 :
    record 288 10 [true,true,false,false,true,false,true,true] = ((15,30),bits [2],bits [96,288]) :=
  split_data data_288_10_011001011 data_288_10_111001011

private theorem data_288_10_1001011 :
    record 288 10 [true,false,false,true,false,true,true] = ((42,84),bits [2],bits [96,144,288]) :=
  split_data data_288_10_01001011 data_288_10_11001011

private theorem data_288_10_001011 :
    record 288 10 [false,false,true,false,true,true] = ((42,84),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0001011 data_288_10_1001011

private theorem data_288_10_00101011 :
    record 288 10 [false,false,true,false,true,false,true,true] = ((12,24),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_010101011 :
    record 288 10 [false,true,false,true,false,true,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_0110101011 :
    record 288 10 [false,true,true,false,true,false,true,false,true,true] = ((3,6),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_1110101011 :
    record 288 10 [true,true,true,false,true,false,true,false,true,true] = ((3,6),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_110101011 :
    record 288 10 [true,true,false,true,false,true,false,true,true] = ((6,12),bits [2],bits [96,288]) :=
  split_data data_288_10_0110101011 data_288_10_1110101011

private theorem data_288_10_10101011 :
    record 288 10 [true,false,true,false,true,false,true,true] = ((6,12),bits [2],bits [96,288]) :=
  split_data data_288_10_010101011 data_288_10_110101011

private theorem data_288_10_0101011 :
    record 288 10 [false,true,false,true,false,true,true] = ((18,36),bits [2],bits [96,144,288]) :=
  split_data data_288_10_00101011 data_288_10_10101011

private theorem data_288_10_001101011 :
    record 288 10 [false,false,true,true,false,true,false,true,true] = ((18,36),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_101101011 :
    record 288 10 [true,false,true,true,false,true,false,true,true] = ((11,22),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_01101011 :
    record 288 10 [false,true,true,false,true,false,true,true] = ((29,58),bits [2],bits [96,144,288]) :=
  split_data data_288_10_001101011 data_288_10_101101011

private theorem data_288_10_011101011 :
    record 288 10 [false,true,true,true,false,true,false,true,true] = ((9,18),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_111101011 :
    record 288 10 [true,true,true,true,false,true,false,true,true] = ((5,10),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_11101011 :
    record 288 10 [true,true,true,false,true,false,true,true] = ((14,28),bits [2],bits [96,288]) :=
  split_data data_288_10_011101011 data_288_10_111101011

private theorem data_288_10_1101011 :
    record 288 10 [true,true,false,true,false,true,true] = ((43,86),bits [2],bits [96,144,288]) :=
  split_data data_288_10_01101011 data_288_10_11101011

private theorem data_288_10_101011 :
    record 288 10 [true,false,true,false,true,true] = ((61,122),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0101011 data_288_10_1101011

private theorem data_288_10_01011 :
    record 288 10 [false,true,false,true,true] = ((103,206),bits [2],bits [96,144,288]) :=
  split_data data_288_10_001011 data_288_10_101011

private theorem data_288_10_0011011 :
    record 288 10 [false,false,true,true,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_001011011 :
    record 288 10 [false,false,true,false,true,true,false,true,true] = ((9,18),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_101011011 :
    record 288 10 [true,false,true,false,true,true,false,true,true] = ((12,24),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_01011011 :
    record 288 10 [false,true,false,true,true,false,true,true] = ((21,42),bits [2],bits [144,288]) :=
  split_data data_288_10_001011011 data_288_10_101011011

private theorem data_288_10_011011011 :
    record 288 10 [false,true,true,false,true,true,false,true,true] = ((6,12),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_111011011 :
    record 288 10 [true,true,true,false,true,true,false,true,true] = ((6,12),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_11011011 :
    record 288 10 [true,true,false,true,true,false,true,true] = ((12,24),bits [2],bits [288]) :=
  split_data data_288_10_011011011 data_288_10_111011011

private theorem data_288_10_1011011 :
    record 288 10 [true,false,true,true,false,true,true] = ((33,66),bits [2],bits [144,288]) :=
  split_data data_288_10_01011011 data_288_10_11011011

private theorem data_288_10_011011 :
    record 288 10 [false,true,true,false,true,true] = ((33,66),bits [2],bits [144,288]) :=
  split_data data_288_10_0011011 data_288_10_1011011

private theorem data_288_10_000111011 :
    record 288 10 [false,false,false,true,true,true,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_100111011 :
    record 288 10 [true,false,false,true,true,true,false,true,true] = ((6,12),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_00111011 :
    record 288 10 [false,false,true,true,true,false,true,true] = ((6,12),bits [2],bits [96,144,288]) :=
  split_data data_288_10_000111011 data_288_10_100111011

private theorem data_288_10_010111011 :
    record 288 10 [false,true,false,true,true,true,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_110111011 :
    record 288 10 [true,true,false,true,true,true,false,true,true] = ((3,6),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_10111011 :
    record 288 10 [true,false,true,true,true,false,true,true] = ((3,6),bits [2],bits [96,288]) :=
  split_data data_288_10_010111011 data_288_10_110111011

private theorem data_288_10_0111011 :
    record 288 10 [false,true,true,true,false,true,true] = ((9,18),bits [2],bits [96,144,288]) :=
  split_data data_288_10_00111011 data_288_10_10111011

private theorem data_288_10_001111011 :
    record 288 10 [false,false,true,true,true,true,false,true,true] = ((12,24),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_101111011 :
    record 288 10 [true,false,true,true,true,true,false,true,true] = ((5,10),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_01111011 :
    record 288 10 [false,true,true,true,true,false,true,true] = ((17,34),bits [2],bits [144,288]) :=
  split_data data_288_10_001111011 data_288_10_101111011

private theorem data_288_10_11111011 :
    record 288 10 [true,true,true,true,true,false,true,true] = ((8,16),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_1111011 :
    record 288 10 [true,true,true,true,false,true,true] = ((25,50),bits [2],bits [144,288]) :=
  split_data data_288_10_01111011 data_288_10_11111011

private theorem data_288_10_111011 :
    record 288 10 [true,true,true,false,true,true] = ((34,68),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0111011 data_288_10_1111011

private theorem data_288_10_11011 :
    record 288 10 [true,true,false,true,true] = ((67,134),bits [2],bits [96,144,288]) :=
  split_data data_288_10_011011 data_288_10_111011

private theorem data_288_10_1011 :
    record 288 10 [true,false,true,true] = ((170,340),bits [2],bits [96,144,288]) :=
  split_data data_288_10_01011 data_288_10_11011

private theorem data_288_10_011 :
    record 288 10 [false,true,true] = ((170,340),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0011 data_288_10_1011

private theorem data_288_10_0000111 :
    record 288 10 [false,false,false,false,true,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_001000111 :
    record 288 10 [false,false,true,false,false,false,true,true,true] = ((9,18),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_101000111 :
    record 288 10 [true,false,true,false,false,false,true,true,true] = ((18,36),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_01000111 :
    record 288 10 [false,true,false,false,false,true,true,true] = ((27,54),bits [2],bits [96,144,288]) :=
  split_data data_288_10_001000111 data_288_10_101000111

private theorem data_288_10_011000111 :
    record 288 10 [false,true,true,false,false,false,true,true,true] = ((6,12),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_111000111 :
    record 288 10 [true,true,true,false,false,false,true,true,true] = ((9,18),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_11000111 :
    record 288 10 [true,true,false,false,false,true,true,true] = ((15,30),bits [2],bits [96,288]) :=
  split_data data_288_10_011000111 data_288_10_111000111

private theorem data_288_10_1000111 :
    record 288 10 [true,false,false,false,true,true,true] = ((42,84),bits [2],bits [96,144,288]) :=
  split_data data_288_10_01000111 data_288_10_11000111

private theorem data_288_10_000111 :
    record 288 10 [false,false,false,true,true,true] = ((42,84),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0000111 data_288_10_1000111

private theorem data_288_10_0100111 :
    record 288 10 [false,true,false,false,true,true,true] = ((2,4),bits [2],bits [96]) := by decide +kernel

private theorem data_288_10_001100111 :
    record 288 10 [false,false,true,true,false,false,true,true,true] = ((18,36),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_101100111 :
    record 288 10 [true,false,true,true,false,false,true,true,true] = ((11,22),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_01100111 :
    record 288 10 [false,true,true,false,false,true,true,true] = ((29,58),bits [2],bits [96,144,288]) :=
  split_data data_288_10_001100111 data_288_10_101100111

private theorem data_288_10_011100111 :
    record 288 10 [false,true,true,true,false,false,true,true,true] = ((9,18),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_111100111 :
    record 288 10 [true,true,true,true,false,false,true,true,true] = ((5,10),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_11100111 :
    record 288 10 [true,true,true,false,false,true,true,true] = ((14,28),bits [2],bits [96,288]) :=
  split_data data_288_10_011100111 data_288_10_111100111

private theorem data_288_10_1100111 :
    record 288 10 [true,true,false,false,true,true,true] = ((43,86),bits [2],bits [96,144,288]) :=
  split_data data_288_10_01100111 data_288_10_11100111

private theorem data_288_10_100111 :
    record 288 10 [true,false,false,true,true,true] = ((45,90),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0100111 data_288_10_1100111

private theorem data_288_10_00111 :
    record 288 10 [false,false,true,true,true] = ((87,174),bits [2],bits [96,144,288]) :=
  split_data data_288_10_000111 data_288_10_100111

private theorem data_288_10_000010111 :
    record 288 10 [false,false,false,false,true,false,true,true,true] = ((9,18),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_100010111 :
    record 288 10 [true,false,false,false,true,false,true,true,true] = ((13,26),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_00010111 :
    record 288 10 [false,false,false,true,false,true,true,true] = ((22,44),bits [2],bits [96,144,288]) :=
  split_data data_288_10_000010111 data_288_10_100010111

private theorem data_288_10_010010111 :
    record 288 10 [false,true,false,false,true,false,true,true,true] = ((16,32),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_110010111 :
    record 288 10 [true,true,false,false,true,false,true,true,true] = ((18,36),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_10010111 :
    record 288 10 [true,false,false,true,false,true,true,true] = ((34,68),bits [2],bits [96,144,288]) :=
  split_data data_288_10_010010111 data_288_10_110010111

private theorem data_288_10_0010111 :
    record 288 10 [false,false,true,false,true,true,true] = ((56,112),bits [2],bits [96,144,288]) :=
  split_data data_288_10_00010111 data_288_10_10010111

private theorem data_288_10_01010111 :
    record 288 10 [false,true,false,true,false,true,true,true] = ((21,42),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_11010111 :
    record 288 10 [true,true,false,true,false,true,true,true] = ((12,24),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_1010111 :
    record 288 10 [true,false,true,false,true,true,true] = ((33,66),bits [2],bits [144,288]) :=
  split_data data_288_10_01010111 data_288_10_11010111

private theorem data_288_10_010111 :
    record 288 10 [false,true,false,true,true,true] = ((89,178),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0010111 data_288_10_1010111

private theorem data_288_10_000110111 :
    record 288 10 [false,false,false,true,true,false,true,true,true] = ((13,26),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_100110111 :
    record 288 10 [true,false,false,true,true,false,true,true,true] = ((7,14),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_00110111 :
    record 288 10 [false,false,true,true,false,true,true,true] = ((20,40),bits [2],bits [96,144,288]) :=
  split_data data_288_10_000110111 data_288_10_100110111

private theorem data_288_10_010110111 :
    record 288 10 [false,true,false,true,true,false,true,true,true] = ((18,36),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_110110111 :
    record 288 10 [true,true,false,true,true,false,true,true,true] = ((8,16),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_10110111 :
    record 288 10 [true,false,true,true,false,true,true,true] = ((26,52),bits [2],bits [96,144,288]) :=
  split_data data_288_10_010110111 data_288_10_110110111

private theorem data_288_10_0110111 :
    record 288 10 [false,true,true,false,true,true,true] = ((46,92),bits [2],bits [96,144,288]) :=
  split_data data_288_10_00110111 data_288_10_10110111

private theorem data_288_10_001110111 :
    record 288 10 [false,false,true,true,true,false,true,true,true] = ((12,24),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_101110111 :
    record 288 10 [true,false,true,true,true,false,true,true,true] = ((5,10),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_01110111 :
    record 288 10 [false,true,true,true,false,true,true,true] = ((17,34),bits [2],bits [144,288]) :=
  split_data data_288_10_001110111 data_288_10_101110111

private theorem data_288_10_11110111 :
    record 288 10 [true,true,true,true,false,true,true,true] = ((8,16),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_1110111 :
    record 288 10 [true,true,true,false,true,true,true] = ((25,50),bits [2],bits [144,288]) :=
  split_data data_288_10_01110111 data_288_10_11110111

private theorem data_288_10_110111 :
    record 288 10 [true,true,false,true,true,true] = ((71,142),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0110111 data_288_10_1110111

private theorem data_288_10_10111 :
    record 288 10 [true,false,true,true,true] = ((160,320),bits [2],bits [96,144,288]) :=
  split_data data_288_10_010111 data_288_10_110111

private theorem data_288_10_0111 :
    record 288 10 [false,true,true,true] = ((247,494),bits [2],bits [96,144,288]) :=
  split_data data_288_10_00111 data_288_10_10111

private theorem data_288_10_000001111 :
    record 288 10 [false,false,false,false,false,true,true,true,true] = ((9,18),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_100001111 :
    record 288 10 [true,false,false,false,false,true,true,true,true] = ((18,36),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_00001111 :
    record 288 10 [false,false,false,false,true,true,true,true] = ((27,54),bits [2],bits [96,144,288]) :=
  split_data data_288_10_000001111 data_288_10_100001111

private theorem data_288_10_010001111 :
    record 288 10 [false,true,false,false,false,true,true,true,true] = ((6,12),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_110001111 :
    record 288 10 [true,true,false,false,false,true,true,true,true] = ((9,18),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_10001111 :
    record 288 10 [true,false,false,false,true,true,true,true] = ((15,30),bits [2],bits [96,288]) :=
  split_data data_288_10_010001111 data_288_10_110001111

private theorem data_288_10_0001111 :
    record 288 10 [false,false,false,true,true,true,true] = ((42,84),bits [2],bits [96,144,288]) :=
  split_data data_288_10_00001111 data_288_10_10001111

private theorem data_288_10_1001111 :
    record 288 10 [true,false,false,true,true,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_001111 :
    record 288 10 [false,false,true,true,true,true] = ((42,84),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0001111 data_288_10_1001111

private theorem data_288_10_000101111 :
    record 288 10 [false,false,false,true,false,true,true,true,true] = ((18,36),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_100101111 :
    record 288 10 [true,false,false,true,false,true,true,true,true] = ((11,22),bits [2],bits [96,144,288]) := by decide +kernel

private theorem data_288_10_00101111 :
    record 288 10 [false,false,true,false,true,true,true,true] = ((29,58),bits [2],bits [96,144,288]) :=
  split_data data_288_10_000101111 data_288_10_100101111

private theorem data_288_10_010101111 :
    record 288 10 [false,true,false,true,false,true,true,true,true] = ((9,18),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_110101111 :
    record 288 10 [true,true,false,true,false,true,true,true,true] = ((5,10),bits [2],bits [96,288]) := by decide +kernel

private theorem data_288_10_10101111 :
    record 288 10 [true,false,true,false,true,true,true,true] = ((14,28),bits [2],bits [96,288]) :=
  split_data data_288_10_010101111 data_288_10_110101111

private theorem data_288_10_0101111 :
    record 288 10 [false,true,false,true,true,true,true] = ((43,86),bits [2],bits [96,144,288]) :=
  split_data data_288_10_00101111 data_288_10_10101111

private theorem data_288_10_1101111 :
    record 288 10 [true,true,false,true,true,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_101111 :
    record 288 10 [true,false,true,true,true,true] = ((43,86),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0101111 data_288_10_1101111

private theorem data_288_10_01111 :
    record 288 10 [false,true,true,true,true] = ((85,170),bits [2],bits [96,144,288]) :=
  split_data data_288_10_001111 data_288_10_101111

private theorem data_288_10_00011111 :
    record 288 10 [false,false,false,true,true,true,true,true] = ((21,42),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_10011111 :
    record 288 10 [true,false,false,true,true,true,true,true] = ((12,24),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_0011111 :
    record 288 10 [false,false,true,true,true,true,true] = ((33,66),bits [2],bits [144,288]) :=
  split_data data_288_10_00011111 data_288_10_10011111

private theorem data_288_10_1011111 :
    record 288 10 [true,false,true,true,true,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_011111 :
    record 288 10 [false,true,true,true,true,true] = ((33,66),bits [2],bits [144,288]) :=
  split_data data_288_10_0011111 data_288_10_1011111

private theorem data_288_10_00111111 :
    record 288 10 [false,false,true,true,true,true,true,true] = ((17,34),bits [2],bits [144,288]) := by decide +kernel

private theorem data_288_10_10111111 :
    record 288 10 [true,false,true,true,true,true,true,true] = ((8,16),bits [2],bits [288]) := by decide +kernel

private theorem data_288_10_0111111 :
    record 288 10 [false,true,true,true,true,true,true] = ((25,50),bits [2],bits [144,288]) :=
  split_data data_288_10_00111111 data_288_10_10111111

private theorem data_288_10_1111111 :
    record 288 10 [true,true,true,true,true,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_288_10_111111 :
    record 288 10 [true,true,true,true,true,true] = ((25,50),bits [2],bits [144,288]) :=
  split_data data_288_10_0111111 data_288_10_1111111

private theorem data_288_10_11111 :
    record 288 10 [true,true,true,true,true] = ((58,116),bits [2],bits [144,288]) :=
  split_data data_288_10_011111 data_288_10_111111

private theorem data_288_10_1111 :
    record 288 10 [true,true,true,true] = ((143,286),bits [2],bits [96,144,288]) :=
  split_data data_288_10_01111 data_288_10_11111

private theorem data_288_10_111 :
    record 288 10 [true,true,true] = ((390,780),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0111 data_288_10_1111

private theorem data_288_10_11 :
    record 288 10 [true,true] = ((560,1120),bits [2],bits [96,144,288]) :=
  split_data data_288_10_011 data_288_10_111

private theorem data_288_10_1 :
    record 288 10 [true] = ((755,1510),bits [2],bits [96,144,288]) :=
  split_data data_288_10_01 data_288_10_11

theorem data_288_10 :
    record 288 10 [] = ((755,1510),bits [2],bits [96,144,288]) :=
  split_data data_288_10_0 data_288_10_1

end Early.Cover.Table
