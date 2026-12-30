module
public import Lott188.All
public import LottPackedSound

/-! Optimality at the right endpoint of the 39-element interval. -/

open Papers.arxiv_2508_03650
namespace Lott.SquareTable

public theorem upper188 : forbidDiffMax posSquareSet 188 ≤ 39 :=
  Lott.Packed.upper (a := 0xffffdfffffefffffdffffeffffdfffefffdffeffdfefdec)
    (k := 38) (by decide) (by decide +kernel) Proof188.key1

#print axioms upper188

end Lott.SquareTable

