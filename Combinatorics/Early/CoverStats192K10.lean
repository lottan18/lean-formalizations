import Early.CoverProfile

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `split_data` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem data_192_10_0 :
    record 192 10 [false] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_192_10_01 :
    record 192 10 [false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_192_10_011 :
    record 192 10 [false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_192_10_111 :
    record 192 10 [true,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_192_10_11 :
    record 192 10 [true,true] = ((0,0),bits [],bits []) :=
  split_data data_192_10_011 data_192_10_111

private theorem data_192_10_1 :
    record 192 10 [true] = ((0,0),bits [],bits []) :=
  split_data data_192_10_01 data_192_10_11

theorem data_192_10 :
    record 192 10 [] = ((0,0),bits [],bits []) :=
  split_data data_192_10_0 data_192_10_1

end Early.Cover.Table
