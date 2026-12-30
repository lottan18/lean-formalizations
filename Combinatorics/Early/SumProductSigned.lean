import Early.SumProductSignedMixed
import Early.SumProductExceptions

/-! Corollary 3.7, including the case of zero in the mixed sumset.
The same-orbit case follows from Lemma 2.4. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r : ℚ} {x y R z : K} {m n : ℕ}

theorem corollary_3_7 (hr : 1 < |r|) (h₁ : r≠2) (h₂ : r≠ -3/2)
    (h₃ : r≠ -2) (h₄ : r≠ -3) (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : n ≤ m) (hd : Disjoint (geometric x (r:K) m) (geometric y (r:K) n)) :
    let B := geometric x (r:K) m
    let C := geometric y (r:K) n
    let A := B ∪ C
    (m+n)^2 + (m+n) ≤ 2*((A+A).card + min (m-1-alpha B C) (n-1) +
      2*min (m-1) n + (n-1)) := by
  intro B C A
  have hg : Regular r := ⟨hr,fun h =>
    ((abs_eq (by norm_num : (0:ℚ)≤2)).mp h).elim h₁ h₃,h₄,h₂⟩
  have ht := signed_cast (K:=K) hr
  by_cases hs : y ∈ orbit x (r:K)
  · have hk : A.card=m+n := by
      unfold A B C
      rw [card_union_of_disjoint hd,signed_card ht hx,signed_card ht hy]
    have hu : Sidon A := by
      apply sidon_orbit hr h₃ hx
      intro a ha
      rcases mem_union.mp ha with ha|ha
      · exact gp_sub ha
      · rw [←orbit_eq (signed_ne ht) hs]
        exact gp_sub ha
    have hp := hu.count
    rw [hk] at hp
    omega
  · have hu := equation_2 B C
    have ho := orbit_flip (signed_ne ht) hs
    have p₁ : 2*(B+B).card=m^2+m := signed_eq9 hg hx m
    have p₂ : 2*(C+C).card=n^2+n := signed_eq9 hg hy n
    have p₃ : ((B+B)∩(C+C)).card ≤ min (m-1) n := signed_eq10 hg hx hs hm
    have p₄ : ((B+B)∩(B+C)).card ≤ min (m-1) n := signed_eq11 hg hx hs m n
    have p₅ : ((C+C)∩(C+B)).card ≤ min (n-1) m := signed_eq11 hg hy ho n m
    rw [add_comm C B] at p₅
    have p₆ : m*n ≤ (B+C).card + min (m-1-alpha B C) (n-1) := signed_eq12 hg hx hy hs hm
    have p₇ := Nat.min_le_left (n-1) m
    unfold A
    linarith

end Early.SumProduct
