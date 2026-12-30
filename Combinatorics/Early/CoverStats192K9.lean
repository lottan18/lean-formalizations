import Early.CoverProfile

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `split_data` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem data_192_9_0 :
    record 192 9 [false] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_192_9_001 :
    record 192 9 [false,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_192_9_101 :
    record 192 9 [true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_192_9_01 :
    record 192 9 [false,true] = ((0,0),bits [],bits []) :=
  split_data data_192_9_001 data_192_9_101

private theorem data_192_9_011 :
    record 192 9 [false,true,true] = ((8,8),bits [1],bits [192]) := by decide +kernel

private theorem data_192_9_111 :
    record 192 9 [true,true,true] = ((23,23),bits [1],bits [192]) := by decide +kernel

private theorem data_192_9_11 :
    record 192 9 [true,true] = ((31,31),bits [1],bits [192]) :=
  split_data data_192_9_011 data_192_9_111

private theorem data_192_9_1 :
    record 192 9 [true] = ((31,31),bits [1],bits [192]) :=
  split_data data_192_9_01 data_192_9_11

theorem data_192_9 :
    record 192 9 [] = ((31,31),bits [1],bits [192]) :=
  split_data data_192_9_0 data_192_9_1

end Early.Cover.Table
