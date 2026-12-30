import Early.CoverProfile

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `split_data` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem data_144_10_0 :
    record 144 10 [false] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_144_10_001 :
    record 144 10 [false,false,true] = ((5,12),bits [2,4],bits [48,72,144]) := by decide +kernel

private theorem data_144_10_00101 :
    record 144 10 [false,false,true,false,true] = ((2,4),bits [2],bits [144]) := by decide +kernel

private theorem data_144_10_010101 :
    record 144 10 [false,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_144_10_110101 :
    record 144 10 [true,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_144_10_10101 :
    record 144 10 [true,false,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_144_10_010101 data_144_10_110101

private theorem data_144_10_0101 :
    record 144 10 [false,true,false,true] = ((2,4),bits [2],bits [144]) :=
  split_data data_144_10_00101 data_144_10_10101

private theorem data_144_10_01101 :
    record 144 10 [false,true,true,false,true] = ((2,4),bits [2],bits [144]) := by decide +kernel

private theorem data_144_10_11101 :
    record 144 10 [true,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_144_10_1101 :
    record 144 10 [true,true,false,true] = ((2,4),bits [2],bits [144]) :=
  split_data data_144_10_01101 data_144_10_11101

private theorem data_144_10_101 :
    record 144 10 [true,false,true] = ((4,8),bits [2],bits [144]) :=
  split_data data_144_10_0101 data_144_10_1101

private theorem data_144_10_01 :
    record 144 10 [false,true] = ((9,20),bits [2,4],bits [48,72,144]) :=
  split_data data_144_10_001 data_144_10_101

private theorem data_144_10_0011 :
    record 144 10 [false,false,true,true] = ((5,12),bits [2,4],bits [48,72,144]) := by decide +kernel

private theorem data_144_10_01011 :
    record 144 10 [false,true,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_144_10_011011 :
    record 144 10 [false,true,true,false,true,true] = ((3,10),bits [2,6],bits [72,144]) := by decide +kernel

private theorem data_144_10_111011 :
    record 144 10 [true,true,true,false,true,true] = ((6,28),bits [2,6],bits [72,144]) := by decide +kernel

private theorem data_144_10_11011 :
    record 144 10 [true,true,false,true,true] = ((9,38),bits [2,6],bits [72,144]) :=
  split_data data_144_10_011011 data_144_10_111011

private theorem data_144_10_1011 :
    record 144 10 [true,false,true,true] = ((9,38),bits [2,6],bits [72,144]) :=
  split_data data_144_10_01011 data_144_10_11011

private theorem data_144_10_011 :
    record 144 10 [false,true,true] = ((14,50),bits [2,4,6],bits [48,72,144]) :=
  split_data data_144_10_0011 data_144_10_1011

private theorem data_144_10_00111 :
    record 144 10 [false,false,true,true,true] = ((3,6),bits [2],bits [144]) := by decide +kernel

private theorem data_144_10_10111 :
    record 144 10 [true,false,true,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_144_10_0111 :
    record 144 10 [false,true,true,true] = ((3,6),bits [2],bits [144]) :=
  split_data data_144_10_00111 data_144_10_10111

private theorem data_144_10_1111 :
    record 144 10 [true,true,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_144_10_111 :
    record 144 10 [true,true,true] = ((3,6),bits [2],bits [144]) :=
  split_data data_144_10_0111 data_144_10_1111

private theorem data_144_10_11 :
    record 144 10 [true,true] = ((17,56),bits [2,4,6],bits [48,72,144]) :=
  split_data data_144_10_011 data_144_10_111

private theorem data_144_10_1 :
    record 144 10 [true] = ((26,76),bits [2,4,6],bits [48,72,144]) :=
  split_data data_144_10_01 data_144_10_11

theorem data_144_10 :
    record 144 10 [] = ((26,76),bits [2,4,6],bits [48,72,144]) :=
  split_data data_144_10_0 data_144_10_1

end Early.Cover.Table
