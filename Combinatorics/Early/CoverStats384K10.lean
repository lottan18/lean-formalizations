import Early.CoverProfile

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `split_data` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem data_384_10_0 :
    record 384 10 [false] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_384_10_001 :
    record 384 10 [false,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_384_10_00101 :
    record 384 10 [false,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_384_10_010101 :
    record 384 10 [false,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_384_10_110101 :
    record 384 10 [true,true,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_384_10_10101 :
    record 384 10 [true,false,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_384_10_010101 data_384_10_110101

private theorem data_384_10_0101 :
    record 384 10 [false,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_384_10_00101 data_384_10_10101

private theorem data_384_10_01101 :
    record 384 10 [false,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_384_10_011101 :
    record 384 10 [false,true,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_384_10_111101 :
    record 384 10 [true,true,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_384_10_11101 :
    record 384 10 [true,true,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_384_10_011101 data_384_10_111101

private theorem data_384_10_1101 :
    record 384 10 [true,true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_384_10_01101 data_384_10_11101

private theorem data_384_10_101 :
    record 384 10 [true,false,true] = ((0,0),bits [],bits []) :=
  split_data data_384_10_0101 data_384_10_1101

private theorem data_384_10_01 :
    record 384 10 [false,true] = ((0,0),bits [],bits []) :=
  split_data data_384_10_001 data_384_10_101

private theorem data_384_10_0011 :
    record 384 10 [false,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_384_10_01011 :
    record 384 10 [false,true,false,true,true] = ((8,8),bits [1],bits [384]) := by decide +kernel

private theorem data_384_10_011011 :
    record 384 10 [false,true,true,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_384_10_111011 :
    record 384 10 [true,true,true,false,true,true] = ((8,8),bits [1],bits [384]) := by decide +kernel

private theorem data_384_10_11011 :
    record 384 10 [true,true,false,true,true] = ((8,8),bits [1],bits [384]) :=
  split_data data_384_10_011011 data_384_10_111011

private theorem data_384_10_1011 :
    record 384 10 [true,false,true,true] = ((16,16),bits [1],bits [384]) :=
  split_data data_384_10_01011 data_384_10_11011

private theorem data_384_10_011 :
    record 384 10 [false,true,true] = ((16,16),bits [1],bits [384]) :=
  split_data data_384_10_0011 data_384_10_1011

private theorem data_384_10_00111 :
    record 384 10 [false,false,true,true,true] = ((8,8),bits [1],bits [384]) := by decide +kernel

private theorem data_384_10_010111 :
    record 384 10 [false,true,false,true,true,true] = ((15,15),bits [1],bits [384]) := by decide +kernel

private theorem data_384_10_110111 :
    record 384 10 [true,true,false,true,true,true] = ((8,8),bits [1],bits [384]) := by decide +kernel

private theorem data_384_10_10111 :
    record 384 10 [true,false,true,true,true] = ((23,23),bits [1],bits [384]) :=
  split_data data_384_10_010111 data_384_10_110111

private theorem data_384_10_0111 :
    record 384 10 [false,true,true,true] = ((31,31),bits [1],bits [384]) :=
  split_data data_384_10_00111 data_384_10_10111

private theorem data_384_10_01111 :
    record 384 10 [false,true,true,true,true] = ((8,8),bits [1],bits [384]) := by decide +kernel

private theorem data_384_10_11111 :
    record 384 10 [true,true,true,true,true] = ((8,8),bits [1],bits [384]) := by decide +kernel

private theorem data_384_10_1111 :
    record 384 10 [true,true,true,true] = ((16,16),bits [1],bits [384]) :=
  split_data data_384_10_01111 data_384_10_11111

private theorem data_384_10_111 :
    record 384 10 [true,true,true] = ((47,47),bits [1],bits [384]) :=
  split_data data_384_10_0111 data_384_10_1111

private theorem data_384_10_11 :
    record 384 10 [true,true] = ((63,63),bits [1],bits [384]) :=
  split_data data_384_10_011 data_384_10_111

private theorem data_384_10_1 :
    record 384 10 [true] = ((63,63),bits [1],bits [384]) :=
  split_data data_384_10_01 data_384_10_11

theorem data_384_10 :
    record 384 10 [] = ((63,63),bits [1],bits [384]) :=
  split_data data_384_10_0 data_384_10_1

end Early.Cover.Table
