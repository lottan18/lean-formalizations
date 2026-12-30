import Early.CoverCertificate

/-! Jenkin–Simpson partition for a prime occurring to the first power.
All parts must fill the same gaps left by the prime-free moduli. -/
open Finset
namespace Early.Cover

def base (p : ℕ) (S : System) := S.filter fun c => ¬ p ∣ c.2
def top (p : ℕ) (S : System) := S.filter fun c => p ∣ c.2
def part (p : ℕ) (T : System) (y : ℕ) := T.filter fun c => c.1%p=y

def Fill (p : ℕ) (B T : System) :=
  ∀ x, ¬ Covered B x → ∀ y < p, ∃ c ∈ part p T y, x ≡ c.1 [MOD c.2/p]

variable {p U : ℕ} {S B T : System}

theorem split_card (p : ℕ) (S : System) : (top p S).card + (base p S).card = S.card :=
  card_filter_add_card_filter_not _

theorem base_subset (p : ℕ) (S : System) : base p S ⊆ S := filter_subset _ _
theorem top_subset (p : ℕ) (S : System) : top p S ⊆ S := filter_subset _ _

theorem base_divides (hp : p.Prime) (h : divides S (p*U)) : divides (base p S) U := by
  intro c hc
  obtain ⟨hc,hn⟩ := mem_filter.mp hc
  exact (hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left (h c hc)

theorem reduced_divides (hp : 0 < p) (h : divides S (p*U))
    (c : Class) (hc : c ∈ top p S) : c.2/p ∣ U :=
  (Nat.div_dvd_iff_dvd_mul (mem_filter.mp hc).2 hp).mpr (h c (mem_filter.mp hc).1)

theorem reduced_injective (hs : Distinct S) (p : ℕ) :
    Set.InjOn (fun c : Class => c.2/p) (↑(top p S) : Set Class) := by
  intro c hc d hd he
  refine hs (mem_filter.mp hc).1 (mem_filter.mp hd).1 ?_
  have hu := congrArg (· * p) he
  exact (Nat.div_mul_cancel (mem_filter.mp hc).2).symm.trans
    (hu.trans (Nat.div_mul_cancel (mem_filter.mp hd).2))

theorem top_card (hp : 0 < p) (hu : 0 < U) (hd : divides S (p*U)) (hs : Distinct S) :
    (top p S).card ≤ (divisors U).card :=
  card_le_card_of_injOn (fun c : Class => c.2/p) (fun c hc =>
    (mem_divisors hu).mpr (reduced_divides hp hd c hc)) (reduced_injective hs p)

theorem prime_fill (hp : p.Prime) (hu : U.Coprime p)
    (hv : Valid S) (hc : Covers S) (hd : divides S (p*U)) : Fill p (base p S) (top p S) := by
  intro x hx y hy
  obtain ⟨z,hz,hr⟩ := Nat.chineseRemainder hu x y
  obtain ⟨c,hcs,hzc⟩ := hc z
  have he : z ≡ c.1 [MOD c.2] := Eq.trans hzc (Nat.mod_eq_of_lt (hv c hcs).2).symm
  by_cases h : p ∣ c.2
  · have hp' := (he.of_dvd h).symm.trans hr
    exact ⟨c,mem_filter.mpr ⟨mem_filter.mpr ⟨hcs,h⟩,Eq.trans hp' (Nat.mod_eq_of_lt hy)⟩,
      (hz.symm.of_dvd (reduced_divides hp.pos hd _ (mem_filter.mpr ⟨hcs,h⟩))).trans
        (he.of_dvd (Nat.div_dvd_of_dvd h))⟩
  · have hm : c ∈ base p S := mem_filter.mpr ⟨hcs,h⟩
    exact (hx ⟨c,hm,hzc.modEq (hz.symm.of_dvd (base_divides hp hd c hm))⟩).elim

theorem Fill.lower (h : Fill p B T) (hb : ¬ Covers B) : p ≤ T.card := by
  obtain ⟨x,hx⟩ := not_forall.mp hb
  have hh : range p ⊆ T.image (fun c => c.1 % p) := by
    intro y hy
    obtain ⟨c,hc,_⟩ := h x hx y (mem_range.mp hy)
    exact mem_image.mpr ⟨c,(mem_filter.mp hc).1,(mem_filter.mp hc).2⟩
  simpa using (card_le_card hh).trans card_image_le

theorem count_parts (hp : 0 < p) (T : System) :
    ∑ y ∈ range p, (part p T y).card = T.card := by
  simpa [part] using sum_fiberwise_of_maps_to (s := T) (t := range p) (g := fun c => c.1 % p)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)) (fun _ => (1 : ℕ))

def singles (p : ℕ) (T : System) := (range p).filter fun y => (part p T y).card = 1

theorem Fill.singles_card (h : Fill p B T) (hp : 0 < p) (hb : ¬ Covers B) :
    2*p ≤ T.card + (singles p T).card := by
  obtain ⟨x,hx⟩ := not_forall.mp hb
  have hu (y) (hy : y ∈ range p) : 2 ≤ (part p T y).card +
      (if (part p T y).card = 1 then 1 else 0) := by
    obtain ⟨c,hc,_⟩ := h x hx y (mem_range.mp hy)
    have := card_pos.mpr (show (part p T y).Nonempty from ⟨c,hc⟩)
    split <;> omega
  simpa [sum_add_distrib,count_parts hp,singles,sum_boole,mul_comm] using sum_le_sum hu

theorem mod_lcm_set {ι : Type} {I : Finset ι} {g : ι → ℕ} {x y : ℕ}
    (h : ∀ i ∈ I, x ≡ y [MOD g i]) : x ≡ y [MOD I.lcm g] := by
  rcases le_total x y with he|he
  · exact (Nat.modEq_iff_dvd' he).mpr (lcm_dvd fun i hi => (Nat.modEq_iff_dvd' he).mp (h i hi))
  · exact ((Nat.modEq_iff_dvd' he).mpr (lcm_dvd fun i hi =>
      (Nat.modEq_iff_dvd' he).mp (h i hi).symm)).symm


theorem single_reduction (hp : 0 < p) (hu : 0 < U) (hd : divides S (p*U)) (hs : Distinct S)
    (h : Fill p (base p S) (top p S)) (hb : ¬ Covers (base p S)) :
    ∃ v, v ∣ U ∧ 2*p ≤ (top p S).card + (divisors v).card ∧
      ∃ r < v, Covers (insert (r,v) (base p S)) := by
  let T := top p S
  let A := singles p T
  obtain ⟨x,hx⟩ := not_forall.mp hb
  have hex (y : ℕ) : ∃ c, y ∈ A → part p T y = {c} := by
    by_cases hy : y ∈ A
    · obtain ⟨c,hc⟩ := card_eq_one.mp (mem_filter.mp hy).2
      exact ⟨c,fun _ => hc⟩
    · exact ⟨(0,0),by simp [hy]⟩
  choose c hc using hex
  have hcy (y) (hy : y ∈ A) : c y ∈ T ∧ (c y).1%p = y := by
    have ht : c y ∈ part p T y := by rw [hc y hy]; simp
    exact mem_filter.mp ht
  let f := fun y => (c y).2 / p
  let v := A.lcm f
  have hv : v ∣ U := lcm_dvd fun y hy => reduced_divides hp hd _ (hcy y hy).1
  have hv' := Nat.pos_of_dvd_of_pos hv hu
  have ha : A.card ≤ (divisors v).card := by
    apply card_le_card_of_injOn f (fun y hy => (mem_divisors hv').mpr (dvd_lcm hy))
    intro y hy z hz he
    have he' := reduced_injective hs p (hcy y hy).1 (hcy z hz).1 he
    rw [←(hcy y hy).2,←(hcy z hz).2,he']
  refine ⟨v,hv,(h.singles_card hp hb).trans (Nat.add_le_add_left ha _),
    x%v,Nat.mod_lt x hv',?_⟩
  have he (z : ℕ) (hz : ¬ Covered (base p S) z) (y : ℕ) (hy : y ∈ A) :
      z ≡ (c y).1 [MOD f y] := by
    obtain ⟨b,hb,he⟩ := h z hz y (mem_range.mp (mem_filter.mp hy).1)
    have hu : b = c y := mem_singleton.mp ((hc y hy) ▸ hb : b ∈ ({c y}:System))
    subst b
    exact he
  intro z
  by_cases hz : Covered (base p S) z
  · exact hz.mono (subset_insert _ _)
  · exact ⟨(x%v,v),mem_insert_self _ _,mod_lcm_set (I := A) (g := f)
      (x := z) (y := x) (fun y hy => (he z hz y hy).trans (he x hx y hy).symm)⟩

end Early.Cover
