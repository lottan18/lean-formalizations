import Early.CoverProfile

/-! Table 1. Arithmetic certificates checked by the Lean kernel.
Large divisor trees are split using `split_data` to limit memory. -/
namespace Early.Cover.Table

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

private theorem data_120_10_0 :
    record 120 10 [false] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_120_10_001 :
    record 120 10 [false,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_120_10_000101 :
    record 120 10 [false,false,false,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_120_10_0100101 :
    record 120 10 [false,true,false,false,true,false,true] = ((5,30),bits [6],bits [60,120]) := by decide +kernel

private theorem data_120_10_1100101 :
    record 120 10 [true,true,false,false,true,false,true] = ((10,60),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_100101 :
    record 120 10 [true,false,false,true,false,true] = ((15,90),bits [6],bits [40,60,120]) :=
  split_data data_120_10_0100101 data_120_10_1100101

private theorem data_120_10_00101 :
    record 120 10 [false,false,true,false,true] = ((15,90),bits [6],bits [40,60,120]) :=
  split_data data_120_10_000101 data_120_10_100101

private theorem data_120_10_010101 :
    record 120 10 [false,true,false,true,false,true] = ((18,108),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_0110101 :
    record 120 10 [false,true,true,false,true,false,true] = ((10,60),bits [6],bits [60,120]) := by decide +kernel

private theorem data_120_10_1110101 :
    record 120 10 [true,true,true,false,true,false,true] = ((19,114),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_110101 :
    record 120 10 [true,true,false,true,false,true] = ((29,174),bits [6],bits [40,60,120]) :=
  split_data data_120_10_0110101 data_120_10_1110101

private theorem data_120_10_10101 :
    record 120 10 [true,false,true,false,true] = ((47,282),bits [6],bits [40,60,120]) :=
  split_data data_120_10_010101 data_120_10_110101

private theorem data_120_10_0101 :
    record 120 10 [false,true,false,true] = ((62,372),bits [6],bits [40,60,120]) :=
  split_data data_120_10_00101 data_120_10_10101

private theorem data_120_10_001101 :
    record 120 10 [false,false,true,true,false,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_120_10_0101101 :
    record 120 10 [false,true,false,true,true,false,true] = ((15,90),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_01101101 :
    record 120 10 [false,true,true,false,true,true,false,true] = ((10,60),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_11101101 :
    record 120 10 [true,true,true,false,true,true,false,true] = ((26,156),bits [6],bits [30,40,60,120]) := by decide +kernel

private theorem data_120_10_1101101 :
    record 120 10 [true,true,false,true,true,false,true] = ((36,216),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_01101101 data_120_10_11101101

private theorem data_120_10_101101 :
    record 120 10 [true,false,true,true,false,true] = ((51,306),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_0101101 data_120_10_1101101

private theorem data_120_10_01101 :
    record 120 10 [false,true,true,false,true] = ((51,306),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_001101 data_120_10_101101

private theorem data_120_10_0011101 :
    record 120 10 [false,false,true,true,true,false,true] = ((18,108),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_1011101 :
    record 120 10 [true,false,true,true,true,false,true] = ((22,132),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_011101 :
    record 120 10 [false,true,true,true,false,true] = ((40,240),bits [6],bits [40,60,120]) :=
  split_data data_120_10_0011101 data_120_10_1011101

private theorem data_120_10_0111101 :
    record 120 10 [false,true,true,true,true,false,true] = ((29,174),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_01111101 :
    record 120 10 [false,true,true,true,true,true,false,true] = ((26,156),bits [6],bits [30,40,60,120]) := by decide +kernel

private theorem data_120_10_11111101 :
    record 120 10 [true,true,true,true,true,true,false,true] = ((16,96),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_1111101 :
    record 120 10 [true,true,true,true,true,false,true] = ((42,252),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_01111101 data_120_10_11111101

private theorem data_120_10_111101 :
    record 120 10 [true,true,true,true,false,true] = ((71,426),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_0111101 data_120_10_1111101

private theorem data_120_10_11101 :
    record 120 10 [true,true,true,false,true] = ((111,666),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_011101 data_120_10_111101

private theorem data_120_10_1101 :
    record 120 10 [true,true,false,true] = ((162,972),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_01101 data_120_10_11101

private theorem data_120_10_101 :
    record 120 10 [true,false,true] = ((224,1344),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_0101 data_120_10_1101

private theorem data_120_10_01 :
    record 120 10 [false,true] = ((224,1344),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_001 data_120_10_101

private theorem data_120_10_00011 :
    record 120 10 [false,false,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_120_10_010011 :
    record 120 10 [false,true,false,false,true,true] = ((25,150),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_110011 :
    record 120 10 [true,true,false,false,true,true] = ((21,126),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_10011 :
    record 120 10 [true,false,false,true,true] = ((46,276),bits [6],bits [40,60,120]) :=
  split_data data_120_10_010011 data_120_10_110011

private theorem data_120_10_0011 :
    record 120 10 [false,false,true,true] = ((46,276),bits [6],bits [40,60,120]) :=
  split_data data_120_10_00011 data_120_10_10011

private theorem data_120_10_01011 :
    record 120 10 [false,true,false,true,true] = ((0,0),bits [],bits []) := by decide +kernel

private theorem data_120_10_0011011 :
    record 120 10 [false,false,true,true,false,true,true] = ((18,108),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_1011011 :
    record 120 10 [true,false,true,true,false,true,true] = ((28,168),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_011011 :
    record 120 10 [false,true,true,false,true,true] = ((46,276),bits [6],bits [40,60,120]) :=
  split_data data_120_10_0011011 data_120_10_1011011

private theorem data_120_10_0111011 :
    record 120 10 [false,true,true,true,false,true,true] = ((15,90),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_01111011 :
    record 120 10 [false,true,true,true,true,false,true,true] = ((8,48),bits [6],bits [30,40,60,120]) := by decide +kernel

private theorem data_120_10_11111011 :
    record 120 10 [true,true,true,true,true,false,true,true] = ((16,96),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_1111011 :
    record 120 10 [true,true,true,true,false,true,true] = ((24,144),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_01111011 data_120_10_11111011

private theorem data_120_10_111011 :
    record 120 10 [true,true,true,false,true,true] = ((39,234),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_0111011 data_120_10_1111011

private theorem data_120_10_11011 :
    record 120 10 [true,true,false,true,true] = ((85,510),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_011011 data_120_10_111011

private theorem data_120_10_1011 :
    record 120 10 [true,false,true,true] = ((85,510),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_01011 data_120_10_11011

private theorem data_120_10_011 :
    record 120 10 [false,true,true] = ((131,786),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_0011 data_120_10_1011

private theorem data_120_10_000111 :
    record 120 10 [false,false,false,true,true,true] = ((25,150),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_0100111 :
    record 120 10 [false,true,false,false,true,true,true] = ((12,72),bits [6],bits [60,120]) := by decide +kernel

private theorem data_120_10_1100111 :
    record 120 10 [true,true,false,false,true,true,true] = ((29,174),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_100111 :
    record 120 10 [true,false,false,true,true,true] = ((41,246),bits [6],bits [40,60,120]) :=
  split_data data_120_10_0100111 data_120_10_1100111

private theorem data_120_10_00111 :
    record 120 10 [false,false,true,true,true] = ((66,396),bits [6],bits [40,60,120]) :=
  split_data data_120_10_000111 data_120_10_100111

private theorem data_120_10_10111 :
    record 120 10 [true,false,true,true,true] = ((45,270),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_0111 :
    record 120 10 [false,true,true,true] = ((111,666),bits [6],bits [40,60,120]) :=
  split_data data_120_10_00111 data_120_10_10111

private theorem data_120_10_0001111 :
    record 120 10 [false,false,false,true,true,true,true] = ((18,108),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_1001111 :
    record 120 10 [true,false,false,true,true,true,true] = ((22,132),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_001111 :
    record 120 10 [false,false,true,true,true,true] = ((40,240),bits [6],bits [40,60,120]) :=
  split_data data_120_10_0001111 data_120_10_1001111

private theorem data_120_10_0101111 :
    record 120 10 [false,true,false,true,true,true,true] = ((29,174),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_01101111 :
    record 120 10 [false,true,true,false,true,true,true,true] = ((26,156),bits [6],bits [30,40,60,120]) := by decide +kernel

private theorem data_120_10_11101111 :
    record 120 10 [true,true,true,false,true,true,true,true] = ((16,96),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_1101111 :
    record 120 10 [true,true,false,true,true,true,true] = ((42,252),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_01101111 data_120_10_11101111

private theorem data_120_10_101111 :
    record 120 10 [true,false,true,true,true,true] = ((71,426),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_0101111 data_120_10_1101111

private theorem data_120_10_01111 :
    record 120 10 [false,true,true,true,true] = ((111,666),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_001111 data_120_10_101111

private theorem data_120_10_011111 :
    record 120 10 [false,true,true,true,true,true] = ((40,240),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_111111 :
    record 120 10 [true,true,true,true,true,true] = ((30,180),bits [6],bits [40,60,120]) := by decide +kernel

private theorem data_120_10_11111 :
    record 120 10 [true,true,true,true,true] = ((70,420),bits [6],bits [40,60,120]) :=
  split_data data_120_10_011111 data_120_10_111111

private theorem data_120_10_1111 :
    record 120 10 [true,true,true,true] = ((181,1086),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_01111 data_120_10_11111

private theorem data_120_10_111 :
    record 120 10 [true,true,true] = ((292,1752),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_0111 data_120_10_1111

private theorem data_120_10_11 :
    record 120 10 [true,true] = ((423,2538),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_011 data_120_10_111

private theorem data_120_10_1 :
    record 120 10 [true] = ((647,3882),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_01 data_120_10_11

theorem data_120_10 :
    record 120 10 [] = ((647,3882),bits [6],bits [30,40,60,120]) :=
  split_data data_120_10_0 data_120_10_1

end Early.Cover.Table
