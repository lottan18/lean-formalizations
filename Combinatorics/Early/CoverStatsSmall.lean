import Early.CoverProfile

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `split_data` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem data_48_9 :
    record 48 9 [] = ((0,0),bits [],bits []) := by decide +kernel

theorem data_60_9 :
    record 60 9 [] = ((25,150),bits [6],bits [30,60]) := by decide +kernel

theorem data_72_9 :
    record 72 9 [] = ((2,4),bits [2],bits [72]) := by decide +kernel

theorem data_80_9 :
    record 80 9 [] = ((1,6),bits [6],bits [80]) := by decide +kernel

theorem data_96_9 :
    record 96 9 [] = ((0,0),bits [],bits []) := by decide +kernel

theorem data_108_9 :
    record 108 9 [] = ((13,52),bits [4],bits [108]) := by decide +kernel

theorem data_60_10 :
    record 60 10 [] = ((0,0),bits [],bits []) := by decide +kernel

theorem data_72_10 :
    record 72 10 [] = ((0,0),bits [],bits []) := by decide +kernel

theorem data_90_10 :
    record 90 10 [] = ((8,96),bits [12],bits [45,90]) := by decide +kernel

theorem data_96_10 :
    record 96 10 [] = ((0,0),bits [],bits []) := by decide +kernel

theorem data_108_10 :
    record 108 10 [] = ((0,0),bits [],bits []) := by decide +kernel

theorem data_160_10 :
    record 160 10 [] = ((5,30),bits [6],bits [160]) := by decide +kernel

end Early.Cover.Table
