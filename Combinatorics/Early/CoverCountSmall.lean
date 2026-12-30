import Early.CoverTally

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `of_split` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem row_12_5 :
    tally 12 5 [] = (1,1) := by decide +kernel

theorem row_24_6 :
    tally 24 6 [] = (3,3) := by decide +kernel

theorem row_24_7 :
    tally 24 7 [] = (0,0) := by decide +kernel

theorem row_36_7 :
    tally 36 7 [] = (4,8) := by decide +kernel

theorem row_48_7 :
    tally 48 7 [] = (7,7) := by decide +kernel

theorem row_36_8 :
    tally 36 8 [] = (0,0) := by decide +kernel

theorem row_48_8 :
    tally 48 8 [] = (0,0) := by decide +kernel

theorem row_72_8 :
    tally 72 8 [] = (35,70) := by decide +kernel

theorem row_96_8 :
    tally 96 8 [] = (15,15) := by decide +kernel

theorem row_48_9 :
    tally 48 9 [] = (0,0) := by decide +kernel

theorem row_60_9 :
    tally 60 9 [] = (25,150) := by decide +kernel

theorem row_72_9 :
    tally 72 9 [] = (2,4) := by decide +kernel

theorem row_80_9 :
    tally 80 9 [] = (1,6) := by decide +kernel

theorem row_96_9 :
    tally 96 9 [] = (0,0) := by decide +kernel

theorem row_108_9 :
    tally 108 9 [] = (13,52) := by decide +kernel

theorem row_60_10 :
    tally 60 10 [] = (0,0) := by decide +kernel

theorem row_72_10 :
    tally 72 10 [] = (0,0) := by decide +kernel

theorem row_90_10 :
    tally 90 10 [] = (8,96) := by decide +kernel

theorem row_96_10 :
    tally 96 10 [] = (0,0) := by decide +kernel

theorem row_108_10 :
    tally 108 10 [] = (0,0) := by decide +kernel

theorem row_160_10 :
    tally 160 10 [] = (5,30) := by decide +kernel

end Early.Cover.Table
