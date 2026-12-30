import Early.CoverProfile

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `split_data` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem data_144_9_0 :
    record 144 9 [false] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_144_9_001 :
    record 144 9 [false,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_144_9_00101 :
    record 144 9 [false,false,true,false,true] = ((1,2),bits [2],bits [48]) := by decide +kernel

private theorem data_144_9_010101 :
    record 144 9 [false,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_144_9_110101 :
    record 144 9 [true,true,false,true,false,true] = ((18,36),bits [2],bits [48,72,144]) := by decide +kernel

private theorem data_144_9_10101 :
    record 144 9 [true,false,true,false,true] = ((18,36),bits [2],bits [48,72,144]) :=
  split_data data_144_9_010101 data_144_9_110101

private theorem data_144_9_0101 :
    record 144 9 [false,true,false,true] = ((19,38),bits [2],bits [48,72,144]) :=
  split_data data_144_9_00101 data_144_9_10101

private theorem data_144_9_01101 :
    record 144 9 [false,true,true,false,true] = ((13,26),bits [2],bits [48,72,144]) := by decide +kernel

private theorem data_144_9_011101 :
    record 144 9 [false,true,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_144_9_111101 :
    record 144 9 [true,true,true,true,false,true] = ((18,36),bits [2],bits [48,72,144]) := by decide +kernel

private theorem data_144_9_11101 :
    record 144 9 [true,true,true,false,true] = ((18,36),bits [2],bits [48,72,144]) :=
  split_data data_144_9_011101 data_144_9_111101

private theorem data_144_9_1101 :
    record 144 9 [true,true,false,true] = ((31,62),bits [2],bits [48,72,144]) :=
  split_data data_144_9_01101 data_144_9_11101

private theorem data_144_9_101 :
    record 144 9 [true,false,true] = ((50,100),bits [2],bits [48,72,144]) :=
  split_data data_144_9_0101 data_144_9_1101

private theorem data_144_9_01 :
    record 144 9 [false,true] = ((50,100),bits [2],bits [48,72,144]) :=
  split_data data_144_9_001 data_144_9_101

private theorem data_144_9_0011 :
    record 144 9 [false,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_144_9_01011 :
    record 144 9 [false,true,false,true,true] = ((27,54),bits [2],bits [48,72,144]) := by decide +kernel

private theorem data_144_9_11011 :
    record 144 9 [true,true,false,true,true] = ((15,30),bits [2],bits [48,144]) := by decide +kernel

private theorem data_144_9_1011 :
    record 144 9 [true,false,true,true] = ((42,84),bits [2],bits [48,72,144]) :=
  split_data data_144_9_01011 data_144_9_11011

private theorem data_144_9_011 :
    record 144 9 [false,true,true] = ((42,84),bits [2],bits [48,72,144]) :=
  split_data data_144_9_0011 data_144_9_1011

private theorem data_144_9_00111 :
    record 144 9 [false,false,true,true,true] = ((22,44),bits [2],bits [48,72,144]) := by decide +kernel

private theorem data_144_9_010111 :
    record 144 9 [false,true,false,true,true,true] = ((16,32),bits [2],bits [72,144]) := by decide +kernel

private theorem data_144_9_110111 :
    record 144 9 [true,true,false,true,true,true] = ((18,36),bits [2],bits [48,72,144]) := by decide +kernel

private theorem data_144_9_10111 :
    record 144 9 [true,false,true,true,true] = ((34,68),bits [2],bits [48,72,144]) :=
  split_data data_144_9_010111 data_144_9_110111

private theorem data_144_9_0111 :
    record 144 9 [false,true,true,true] = ((56,112),bits [2],bits [48,72,144]) :=
  split_data data_144_9_00111 data_144_9_10111

private theorem data_144_9_01111 :
    record 144 9 [false,true,true,true,true] = ((21,42),bits [2],bits [72,144]) := by decide +kernel

private theorem data_144_9_11111 :
    record 144 9 [true,true,true,true,true] = ((12,24),bits [2],bits [144]) := by decide +kernel

private theorem data_144_9_1111 :
    record 144 9 [true,true,true,true] = ((33,66),bits [2],bits [72,144]) :=
  split_data data_144_9_01111 data_144_9_11111

private theorem data_144_9_111 :
    record 144 9 [true,true,true] = ((89,178),bits [2],bits [48,72,144]) :=
  split_data data_144_9_0111 data_144_9_1111

private theorem data_144_9_11 :
    record 144 9 [true,true] = ((131,262),bits [2],bits [48,72,144]) :=
  split_data data_144_9_011 data_144_9_111

private theorem data_144_9_1 :
    record 144 9 [true] = ((181,362),bits [2],bits [48,72,144]) :=
  split_data data_144_9_01 data_144_9_11

theorem data_144_9 :
    record 144 9 [] = ((181,362),bits [2],bits [48,72,144]) :=
  split_data data_144_9_0 data_144_9_1

end Early.Cover.Table
