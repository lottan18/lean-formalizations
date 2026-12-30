import Early.SumProductQualitative

/-! Equations (9), (10), (11) with signed starting points and
signed ratio. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r : ℚ} {x y R z : K} {m n : ℕ}

theorem signed_pow_inj (hr : 1 < |R|) (hx : x ≠ 0) :
    Function.Injective (fun i : ℕ => x*R^i) := by
  intro i j he
  have := signed_identity (a:=i) (b:=j) hr hx (by simpa using he)
  omega

theorem signed_card (hr : 1 < |R|) (hx : x ≠ 0) (m : ℕ) : (geometric x R m).card=m := by
  rw [geometric,card_image_of_injective _ (signed_pow_inj hr hx),card_range]

omit [IsStrictOrderedRing K] in
theorem gp_sub {v : K} (hv : v ∈ geometric x R m) : v ∈ orbit x R := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  exact ⟨i,by simp⟩

theorem signed_eq9 (hr : Regular r) (hx : x ≠ 0) (m : ℕ) :
    let B := geometric x (r:K) m
    2*(B+B).card=m^2+m := by
  intro B
  have ht : Sidon B := sidon_orbit hr.1 (ne_neg_two hr.2.1) hx (fun _ hv => gp_sub hv)
  have hu := ht.count
  rw [show B.card=m from signed_card (signed_cast hr.1) hx m] at hu
  exact hu

theorem signed_eq10 (hr : Regular r) (hx : x ≠ 0)
    (hs : y ∉ orbit x (r:K)) (hm : n ≤ m) :
    let B := geometric x (r:K) m
    let C := geometric y (r:K) n
    ((B+B) ∩ (C+C)).card ≤ min (m-1) n := by
  intro B C
  let T := (B+B) ∩ (C+C)
  choose! a b hab hb hB using fun z (hz : z ∈ T) => sorted_repr (mem_inter.mp hz).1
  choose! c d hcd hd hC using fun z (hz : z ∈ T) => sorted_repr (mem_inter.mp hz).2
  have he (z : K) (hz : z ∈ T) := (hB z hz).trans (hC z hz).symm
  apply family_bound (T := T) a b c d
  · intro z hz w hw
    apply Parallel.shift
    apply parallel_i hr hx hs (by exact_mod_cast hab z hz) (by exact_mod_cast hcd z hz)
      (by exact_mod_cast hab w hw) (by exact_mod_cast hcd w hw)
    · simpa using he z hz
    · simpa using he w hw
  · intro z hz w hw ha hb _ _
    rw [←hB z hz,←hB w hw,ha,hb]
  · intro z hz
    have hgap : a z ≠ b z ∨ c z ≠ d z := by
      by_contra! h
      have ht := he z hz
      rw [h.1,h.2] at ht
      apply orbit_cancel (signed_ne (signed_cast hr.1)) hs (b z) (d z)
      rw [zpow_natCast,zpow_natCast]
      linarith
    have := hab z hz
    have := hb z hz
    have := hcd z hz
    have := hd z hz
    unfold low
    omega

theorem signed_eq11 (hr : Regular r) (hx : x ≠ 0)
    (hs : y ∉ orbit x (r:K)) (m n : ℕ) :
    let B := geometric x (r:K) m
    let C := geometric y (r:K) n
    ((B+B) ∩ (B+C)).card ≤ min (m-1) n := by
  intro B C
  let T := (B+B) ∩ (B+C)
  choose! a b hab hb hB using fun z (hz : z ∈ T) => sorted_repr (mem_inter.mp hz).1
  choose! c d hc hd hC using fun z (hz : z ∈ T) => cross_repr (mem_inter.mp hz).2
  have he (z : K) (hz : z ∈ T) := (hB z hz).trans (hC z hz).symm
  apply family_bound (T := T) a b c d
  · intro z hz w hw
    apply Parallel.shift
    apply parallel_ii hr hx hs (by exact_mod_cast hab z hz) (by exact_mod_cast hab w hw)
    · simpa using he z hz
    · simpa using he w hw
  · intro z hz w hw ha hb _ _
    rw [←hB z hz,←hB w hw,ha,hb]
  · intro z hz
    have hsep : Separate x y (r:K) := by
      intro i j
      simpa using orbit_cancel (signed_ne (signed_cast hr.1)) hs (i:ℤ) (j:ℤ)
    have := mixed_gap hsep (he z hz)
    have := hab z hz
    have := hb z hz
    have := hc z hz
    have := hd z hz
    unfold low
    omega

end Early.SumProduct
