import Early.CoverCertificate

/-! The displayed systems (1), (2), (3) with their stated periods. -/
open Finset
namespace Early.Cover

def first : System := {(0,2),(0,3),(1,4),(3,8),(7,12),(23,24)}
def five : System := {(0,2),(0,3),(1,4),(1,6),(11,12)}
def krukenberg : System :=
  {(2,3),(0,4),(1,6),(2,8),(0,9),(3,12),(6,16),(3,18),(6,24),(33,36),(46,48)}

def Test (S : System) (M k lower : ℕ) :=
  Valid S ∧ (∀ a ∈ S, ∀ b ∈ S, a.2 = b.2 → a=b) ∧ S.card = k ∧ high S lower ∧
    divides S M ∧ ∀ x ∈ range M, Covered S x

theorem Test.spec {S : System} {M k lower : ℕ} (ht : Test S M k lower) (hm : 0 < M) :
    Valid S ∧ Distinct S ∧ S.card = k ∧ high S lower ∧ Covers S := by
  obtain ⟨hv,hs,hk,hl,hd,hc⟩ := ht
  exact ⟨hv,fun a ha b hb => hs a ha b hb,hk,hl,(finite_test hm hd).mpr hc⟩

theorem equation_1 : Valid first ∧ Distinct first ∧ first.card = 6 ∧ high first 2 ∧ Covers first :=
  Test.spec (M := 24) (by unfold Test Valid high divides Covered; decide +kernel) (by decide)

theorem equation_2 : Valid five ∧ Distinct five ∧ five.card = 5 ∧ high five 2 ∧ Covers five :=
  Test.spec (M := 12) (by unfold Test Valid high divides Covered; decide +kernel) (by decide)

set_option maxHeartbeats 1200000 in
theorem equation_3 : Valid krukenberg ∧ Distinct krukenberg ∧ krukenberg.card = 11 ∧
    high krukenberg 3 ∧ Covers krukenberg :=
  Test.spec (M := 144) (by unfold Test Valid high divides Covered; decide +kernel) (by decide)

end Early.Cover
