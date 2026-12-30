import Early.CoverProfile

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `split_data` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem data_216_10_0 :
    record 216 10 [false] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_216_10_001 :
    record 216 10 [false,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_216_10_00101 :
    record 216 10 [false,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_216_10_010101 :
    record 216 10 [false,true,false,true,false,true] = ((9,36),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_0110101 :
    record 216 10 [false,true,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_216_10_01110101 :
    record 216 10 [false,true,true,true,false,true,false,true] = ((8,32),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_11110101 :
    record 216 10 [true,true,true,true,false,true,false,true] = ((4,16),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_1110101 :
    record 216 10 [true,true,true,false,true,false,true] = ((12,48),bits [4],bits [108,216]) :=
  split_data data_216_10_01110101 data_216_10_11110101

private theorem data_216_10_110101 :
    record 216 10 [true,true,false,true,false,true] = ((12,48),bits [4],bits [108,216]) :=
  split_data data_216_10_0110101 data_216_10_1110101

private theorem data_216_10_10101 :
    record 216 10 [true,false,true,false,true] = ((21,84),bits [4],bits [108,216]) :=
  split_data data_216_10_010101 data_216_10_110101

private theorem data_216_10_0101 :
    record 216 10 [false,true,false,true] = ((21,84),bits [4],bits [108,216]) :=
  split_data data_216_10_00101 data_216_10_10101

private theorem data_216_10_001101 :
    record 216 10 [false,false,true,true,false,true] = ((10,40),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_0101101 :
    record 216 10 [false,true,false,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_216_10_01101101 :
    record 216 10 [false,true,true,false,true,true,false,true] = ((10,40),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_11101101 :
    record 216 10 [true,true,true,false,true,true,false,true] = ((6,24),bits [4],bits [216]) := by decide +kernel

private theorem data_216_10_1101101 :
    record 216 10 [true,true,false,true,true,false,true] = ((16,64),bits [4],bits [108,216]) :=
  split_data data_216_10_01101101 data_216_10_11101101

private theorem data_216_10_101101 :
    record 216 10 [true,false,true,true,false,true] = ((16,64),bits [4],bits [108,216]) :=
  split_data data_216_10_0101101 data_216_10_1101101

private theorem data_216_10_01101 :
    record 216 10 [false,true,true,false,true] = ((26,104),bits [4],bits [108,216]) :=
  split_data data_216_10_001101 data_216_10_101101

private theorem data_216_10_0011101 :
    record 216 10 [false,false,true,true,true,false,true] = ((9,36),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_1011101 :
    record 216 10 [true,false,true,true,true,false,true] = ((8,32),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_011101 :
    record 216 10 [false,true,true,true,false,true] = ((17,68),bits [4],bits [108,216]) :=
  split_data data_216_10_0011101 data_216_10_1011101

private theorem data_216_10_0111101 :
    record 216 10 [false,true,true,true,true,false,true] = ((12,48),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_1111101 :
    record 216 10 [true,true,true,true,true,false,true] = ((10,40),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_111101 :
    record 216 10 [true,true,true,true,false,true] = ((22,88),bits [4],bits [108,216]) :=
  split_data data_216_10_0111101 data_216_10_1111101

private theorem data_216_10_11101 :
    record 216 10 [true,true,true,false,true] = ((39,156),bits [4],bits [108,216]) :=
  split_data data_216_10_011101 data_216_10_111101

private theorem data_216_10_1101 :
    record 216 10 [true,true,false,true] = ((65,260),bits [4],bits [108,216]) :=
  split_data data_216_10_01101 data_216_10_11101

private theorem data_216_10_101 :
    record 216 10 [true,false,true] = ((86,344),bits [4],bits [108,216]) :=
  split_data data_216_10_0101 data_216_10_1101

private theorem data_216_10_01 :
    record 216 10 [false,true] = ((86,344),bits [4],bits [108,216]) :=
  split_data data_216_10_001 data_216_10_101

private theorem data_216_10_0011 :
    record 216 10 [false,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_216_10_001011 :
    record 216 10 [false,false,true,false,true,true] = ((14,56),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_0101011 :
    record 216 10 [false,true,false,true,false,true,true] = ((9,36),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_1101011 :
    record 216 10 [true,true,false,true,false,true,true] = ((16,64),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_101011 :
    record 216 10 [true,false,true,false,true,true] = ((25,100),bits [4],bits [108,216]) :=
  split_data data_216_10_0101011 data_216_10_1101011

private theorem data_216_10_01011 :
    record 216 10 [false,true,false,true,true] = ((39,156),bits [4],bits [108,216]) :=
  split_data data_216_10_001011 data_216_10_101011

private theorem data_216_10_0011011 :
    record 216 10 [false,false,true,true,false,true,true] = ((1,4),bits [4],bits [108]) := by decide +kernel

private theorem data_216_10_1011011 :
    record 216 10 [true,false,true,true,false,true,true] = ((11,44),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_011011 :
    record 216 10 [false,true,true,false,true,true] = ((12,48),bits [4],bits [108,216]) :=
  split_data data_216_10_0011011 data_216_10_1011011

private theorem data_216_10_0111011 :
    record 216 10 [false,true,true,true,false,true,true] = ((7,28),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_01111011 :
    record 216 10 [false,true,true,true,true,false,true,true] = ((7,28),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_11111011 :
    record 216 10 [true,true,true,true,true,false,true,true] = ((3,12),bits [4],bits [216]) := by decide +kernel

private theorem data_216_10_1111011 :
    record 216 10 [true,true,true,true,false,true,true] = ((10,40),bits [4],bits [108,216]) :=
  split_data data_216_10_01111011 data_216_10_11111011

private theorem data_216_10_111011 :
    record 216 10 [true,true,true,false,true,true] = ((17,68),bits [4],bits [108,216]) :=
  split_data data_216_10_0111011 data_216_10_1111011

private theorem data_216_10_11011 :
    record 216 10 [true,true,false,true,true] = ((29,116),bits [4],bits [108,216]) :=
  split_data data_216_10_011011 data_216_10_111011

private theorem data_216_10_1011 :
    record 216 10 [true,false,true,true] = ((68,272),bits [4],bits [108,216]) :=
  split_data data_216_10_01011 data_216_10_11011

private theorem data_216_10_011 :
    record 216 10 [false,true,true] = ((68,272),bits [4],bits [108,216]) :=
  split_data data_216_10_0011 data_216_10_1011

private theorem data_216_10_000111 :
    record 216 10 [false,false,false,true,true,true] = ((14,56),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_0100111 :
    record 216 10 [false,true,false,false,true,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_216_10_01100111 :
    record 216 10 [false,true,true,false,false,true,true,true] = ((10,40),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_11100111 :
    record 216 10 [true,true,true,false,false,true,true,true] = ((6,24),bits [4],bits [216]) := by decide +kernel

private theorem data_216_10_1100111 :
    record 216 10 [true,true,false,false,true,true,true] = ((16,64),bits [4],bits [108,216]) :=
  split_data data_216_10_01100111 data_216_10_11100111

private theorem data_216_10_100111 :
    record 216 10 [true,false,false,true,true,true] = ((16,64),bits [4],bits [108,216]) :=
  split_data data_216_10_0100111 data_216_10_1100111

private theorem data_216_10_00111 :
    record 216 10 [false,false,true,true,true] = ((30,120),bits [4],bits [108,216]) :=
  split_data data_216_10_000111 data_216_10_100111

private theorem data_216_10_0010111 :
    record 216 10 [false,false,true,false,true,true,true] = ((12,48),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_1010111 :
    record 216 10 [true,false,true,false,true,true,true] = ((11,44),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_010111 :
    record 216 10 [false,true,false,true,true,true] = ((23,92),bits [4],bits [108,216]) :=
  split_data data_216_10_0010111 data_216_10_1010111

private theorem data_216_10_0110111 :
    record 216 10 [false,true,true,false,true,true,true] = ((12,48),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_1110111 :
    record 216 10 [true,true,true,false,true,true,true] = ((10,40),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_110111 :
    record 216 10 [true,true,false,true,true,true] = ((22,88),bits [4],bits [108,216]) :=
  split_data data_216_10_0110111 data_216_10_1110111

private theorem data_216_10_10111 :
    record 216 10 [true,false,true,true,true] = ((45,180),bits [4],bits [108,216]) :=
  split_data data_216_10_010111 data_216_10_110111

private theorem data_216_10_0111 :
    record 216 10 [false,true,true,true] = ((75,300),bits [4],bits [108,216]) :=
  split_data data_216_10_00111 data_216_10_10111

private theorem data_216_10_001111 :
    record 216 10 [false,false,true,true,true,true] = ((14,56),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_101111 :
    record 216 10 [true,false,true,true,true,true] = ((16,64),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_01111 :
    record 216 10 [false,true,true,true,true] = ((30,120),bits [4],bits [108,216]) :=
  split_data data_216_10_001111 data_216_10_101111

private theorem data_216_10_011111 :
    record 216 10 [false,true,true,true,true,true] = ((11,44),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_111111 :
    record 216 10 [true,true,true,true,true,true] = ((10,40),bits [4],bits [108,216]) := by decide +kernel

private theorem data_216_10_11111 :
    record 216 10 [true,true,true,true,true] = ((21,84),bits [4],bits [108,216]) :=
  split_data data_216_10_011111 data_216_10_111111

private theorem data_216_10_1111 :
    record 216 10 [true,true,true,true] = ((51,204),bits [4],bits [108,216]) :=
  split_data data_216_10_01111 data_216_10_11111

private theorem data_216_10_111 :
    record 216 10 [true,true,true] = ((126,504),bits [4],bits [108,216]) :=
  split_data data_216_10_0111 data_216_10_1111

private theorem data_216_10_11 :
    record 216 10 [true,true] = ((194,776),bits [4],bits [108,216]) :=
  split_data data_216_10_011 data_216_10_111

private theorem data_216_10_1 :
    record 216 10 [true] = ((280,1120),bits [4],bits [108,216]) :=
  split_data data_216_10_01 data_216_10_11

theorem data_216_10 :
    record 216 10 [] = ((280,1120),bits [4],bits [108,216]) :=
  split_data data_216_10_0 data_216_10_1

end Early.Cover.Table
