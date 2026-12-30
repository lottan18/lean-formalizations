import Early.CoverClassify
import Early.CoverCountSmall
import Early.CoverCount144K9
import Early.CoverCount192K9

/-! Table 1 through k = 9. The last of these rows differs from
the printed 248 supports and 585 classes. The increase is by five
supports and twenty classes. The additional system in CoverPrimitive
gives one of the new supports. -/
namespace Early.Cover.Table

theorem count_nil (k : ℕ) : count (combine k []) = (0,0) := rfl

theorem count_cons {M k a b c d : ℕ} {ms : List ℕ}
    (h : tally M k [] = (a,b)) (ht : count (combine k ms) = (c,d)) :
    count (combine k (M::ms)) = (a+c,b+d) := by
  change count (table M k ++ combine k ms) = _
  change count (table M k) = _ at h
  rw [count_append,h,ht]
  rfl

theorem table_5 : Classifies 5 1 1 := by
  apply classify (by decide) (by decide)
  exact count_cons row_12_5 (count_nil 5)

theorem table_6 : Classifies 6 3 3 := by
  apply classify (by decide) (by decide)
  exact count_cons row_24_6 (count_nil 6)

theorem table_7 : Classifies 7 11 15 := by
  apply classify (by decide) (by decide)
  exact count_cons row_24_7 (count_cons row_36_7 (count_cons row_48_7 (count_nil 7)))

theorem table_8 : Classifies 8 50 85 := by
  apply classify (by decide) (by decide)
  exact count_cons row_36_8 (count_cons row_48_8 (count_cons row_72_8 (count_cons row_96_8 (count_nil 8))))

theorem table_9 : Classifies 9 253 605 := by
  apply classify (by decide) (by decide)
  exact count_cons row_48_9 (count_cons row_60_9 (count_cons row_72_9 (count_cons row_80_9 (count_cons row_96_9 (count_cons row_108_9 (count_cons row_144_9 (count_cons row_192_9 (count_nil 9))))))))

end Early.Cover.Table
