import Early.CoverScheduler

/-! The numeric certificates check three things in Lean: every divisor
needed in a period is present, its stage and capacity are correct, and
the pruned partition test has the stated outcome. -/
open Finset
namespace Early.Cover

abbrev Machine := ℕ × ℕ × List Event

def certified (M lower k : ℕ) (G : List ℕ) (d : Machine) :=
  let D := d.1
  let U := d.2.1
  let es := d.2.2
  (0 < U) && (D*U == M) && allDivisors M lower es &&
    schedule D U 1 es && check G es [U] k true

def high (S : System) (l : ℕ) := ∀ c ∈ S, l ≤ c.2
def divides (S : System) (M : ℕ) := ∀ c ∈ S, c.2 ∣ M

variable {M lower k : ℕ} {G : List ℕ} {d : Machine} {S : System} {c : Class}

theorem certificate (h : certified M lower k G d) (hp : 0 < M)
    (hv : Valid S) (hc : Covers S) (hl : high S lower)
    (hd : divides S M) (hs : Distinct S) (hb : S.card ≤ k) :
    S.card = k ∧ ∀ c ∈ S, c.2 ∈ G := by
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hu,he⟩,ha⟩,hw⟩,ht⟩ := h
  exact checked_system hu hv hc (by rw [he]; exact hd)
    (distinct_available hp ha hd hl hs) hw ht hb

def extraCertified (M k v : ℕ) (d : Machine) :=
  certified M 3 (k+1) [] d &&
    ((if 3 ≤ v then 2 else 1) ≤ (d.2.2.map Prod.fst).count v)

theorem extra_certificate (h : extraCertified M k c.2 d) (hp : 0 < M)
    (hv : Valid S) (hc : Covers (insert c S)) (hl : high S 3)
    (hd : divides S M) (hs : Distinct S) (hb : S.card ≤ k)
    (hm : c.2 ∣ M) (h₂ : 2 ≤ c.2) (hr : c.1 < c.2) : False := by
  simp only [extraCertified,certified,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hu,he⟩,ha⟩,hw⟩,ht⟩,hc'⟩ := h
  have hs' : Available (insert c S) d.2.2 := by
    intro m
    rw [filter_insert]
    split
    next hcm =>
      subst m
      refine (card_insert_le _ _).trans (le_trans ?_ hc')
      split
      · have hh : (S.filter (fun i => i.2=c.2)).card ≤ 1 :=
          card_le_one.mpr fun x hx y hy => hs (mem_filter.mp hx).1 (mem_filter.mp hy).1
            ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
        omega
      next h =>
        rw [filter_eq_empty_iff.mpr (fun i hi => by have := hl i hi; omega)]
        simp
    · exact distinct_available hp ha hd hl hs m
  have hv' : Valid (insert c S) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact ⟨h₂,hr⟩
    · exact hv i h
  have hd' : divides (insert c S) (d.1*d.2.1) := by
    rw [he]
    exact fun i hi => (mem_insert.mp hi).elim (fun h => h.symm ▸ hm) (hd i)
  have hh := checked_system hu hv' hc hd' hs' hw ht ((card_insert_le _ _).trans (by omega))
  exact List.not_mem_nil (hh.2 c (mem_insert_self _ _))

def divisors (n : ℕ) := (range (n+1)).filter (· ∣ n)
theorem mem_divisors {n d : ℕ} (hn : 0 < n) : d ∈ divisors n ↔ d ∣ n := by
  rw [divisors,mem_filter,mem_range]
  exact and_iff_right_of_imp (fun hd => Nat.lt_succ_of_le (Nat.le_of_dvd hn hd))

end Early.Cover
