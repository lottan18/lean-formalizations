import Early.CoverTableRows
import Early.CoverCount120K10
import Early.CoverCount144K10
import Early.CoverCount192K10
import Early.CoverCount216K10
import Early.CoverCount288K10
import Early.CoverCount384K10

/-! Table 1, last row. We find 1,784 supports and 6,777 primitive
affine classes, in place of 1,652 and 6,267. The computations by exact
period and by initial segment of the support use the same affine
equivalence relation as Proposition 2.7. This numerical correction
does not affect Propositions 1.2 or 3.2. -/
namespace Early.Cover.Table

theorem table_10 : Classifies 10 1784 6777 := by
  apply classify (by decide) (by decide)
  exact count_cons row_60_10 (count_cons row_72_10 (count_cons row_90_10 (count_cons row_96_10 (count_cons row_108_10 (count_cons row_120_10 (count_cons row_144_10 (count_cons row_160_10 (count_cons row_192_10 (count_cons row_216_10 (count_cons row_288_10 (count_cons row_384_10 (count_nil 10))))))))))))

theorem table_1 :
    Classifies 5 1 1 ∧ Classifies 6 3 3 ∧ Classifies 7 11 15 ∧
    Classifies 8 50 85 ∧ Classifies 9 253 605 ∧ Classifies 10 1784 6777 :=
  ⟨table_5,table_6,table_7,table_8,table_9,table_10⟩

theorem prime_factors {k p : ℕ} {S : System} {c : Class} (h : Member k S) (hk : k ≤ 10)
    (hp : Primitive k S) (hc : c ∈ S) (hprime : p.Prime) (hd : p ∣ c.2) : p ≤ 5 := by
  have hl := (five_lower h.1 h.2.1 h.2.2.2.1).trans h.2.2.1.le
  have ht : ∀ M ∈ candidates k, M ∣ 2^7 * 3^3 * 5 := by
    interval_cases k <;> decide +kernel
  have hu := hd.trans ((divides_period hc).trans (ht _ (period_candidate h hk hp)))
  rcases hprime.dvd_mul.mp hu with h|h
  · rcases hprime.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hprime.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) (hprime.dvd_of_dvd_pow h)
      omega
  · exact Nat.le_of_dvd (by decide) h

end Early.Cover.Table
