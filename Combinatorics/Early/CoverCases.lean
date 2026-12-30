import Early.CoverDensity

/-! The direct case split for Proposition 2.5, independently of the
period bound in §3. We can pad a shorter cover by unused large moduli.
For the six small triples left by the density estimates we exhibit
two uncovered integers at distance at most the third modulus. This
is a convenient form of the short CRT checks in the paper. -/
open Finset
namespace Early.Cover.Cases

variable {a b c d r s t u n : ℕ} {S : System}

def gaps (a b c M : ℕ) :=
  ∀ r ∈ range a, ∀ s ∈ range b, ∀ t ∈ range c,
    ∃ x ∈ range M, ∃ j ∈ range (c+1), 0 < j ∧
      ¬ Covered {(r,a),(s,b),(t,c)} x ∧ ¬ Covered {(r,a),(s,b),(t,c)} (x+j)

set_option maxHeartbeats 3000000 in
private theorem small_gaps :
    gaps 2 3 4 12 ∧ gaps 2 3 5 30 ∧ gaps 2 4 5 20 ∧ gaps 2 4 6 12 ∧
    gaps 2 4 7 28 ∧ gaps 2 5 6 30 := by
  unfold gaps Covered
  decide +kernel

private theorem no_last {M : ℕ} (hg : gaps a b c M) (hr : r < a) (hs : s < b)
    (ht : t < c) (hd : c < d) (hc : Covers {(r,a),(s,b),(t,c),(u,d)}) : False := by
  obtain ⟨x,_,j,hj,hp,hx,hy⟩ := hg r (mem_range.mpr hr) s (mem_range.mpr hs) t (mem_range.mpr ht)
  have hf (z : ℕ) (hz : ¬ Covered {(r,a),(s,b),(t,c)} z) : z%d = u := by
    obtain ⟨e,he,hu⟩ := hc z
    have h : e = (u,d) := by
      by_contra hn
      exact hz ⟨e,by simp at he ⊢; tauto,hu⟩
    subst e
    exact hu
  have hdiv := (Nat.modEq_iff_dvd' (Nat.le_add_right x j) (n := d)).mp
    ((hf x hx).trans (hf (x+j) hy).symm)
  rw [Nat.add_sub_cancel_left] at hdiv
  have := Nat.le_of_dvd hp hdiv
  have := mem_range.mp hj
  omega

private theorem overlap (hv : Valid S) (hc : Covers S) (hr : (r,2) ∈ S) (hs : (s,3) ∈ S) :
    (7:ℚ)/6 ≤ R S := by
  have ht : ∀ r ∈ range 2, ∀ s ∈ range 3, ∃ x ∈ range 6, x%2=r ∧ x%3=s := by decide
  obtain ⟨x,hx,h₂,h₃⟩ := ht r (mem_range.mpr (hv _ hr).2) s (mem_range.mpr (hv _ hs).2)
  let L := period S
  have hp : 0 < L := hv.period_pos
  have h6 : 6 ∣ L := by
    have h2 : 2 ∣ L := divides_period hr
    have h3 : 3 ∣ L := divides_period hs
    omega
  have hle (y : ℕ) (_ : y ∈ range L) :
      1 + (if y%6=x then 1 else 0) ≤ (S.filter (Meets y)).card := by
    split
    · rename_i hh
      have hsub : ({(r,2),(s,3)} : System) ⊆ S.filter (Meets y) := by
        intro e he
        simp at he
        rcases he with rfl|rfl
        · exact mem_filter.mpr ⟨hr,by change y%2=r; rw [←Nat.mod_mod_of_dvd y (by decide : 2 ∣ 6),hh,h₂]⟩
        · exact mem_filter.mpr ⟨hs,by change y%3=s; rw [←Nat.mod_mod_of_dvd y (by decide : 3 ∣ 6),hh,h₃]⟩
      simpa using card_le_card hsub
    · obtain ⟨e,he,hu⟩ := hc y
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hu⟩⟩
  have h := sum_le_sum hle
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,sum_boole,Nat.cast_id,
    class_card (by decide) (mem_range.mp hx) h6,
    incidence_count hv (fun _ h => divides_period h)] at h
  have hu : R S * (L:ℚ) = ∑ c ∈ S, ((L/c.2:ℕ):ℚ) := by
    rw [R,sum_mul]
    refine sum_congr rfl fun c hc => ?_
    have h : 0 < c.2 := by have := hv _ hc; omega
    rw [div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity : (c.2:ℚ) ≠ 0)]
    exact_mod_cast (Nat.div_mul_cancel (divides_period hc)).symm
  have h₁ : (L:ℚ) + ((L/6:ℕ):ℚ) ≤ ∑ c ∈ S, ((L/c.2:ℕ):ℚ) := by exact_mod_cast h
  have h₂ : ((L/6:ℕ):ℚ)*6 = (L:ℚ) := by exact_mod_cast Nat.div_mul_cancel h6
  rw [←mul_le_mul_iff_of_pos_right (show 0 < (L:ℚ) by positivity),hu]
  linarith

private theorem recip (ha : 0 < a) (hb : a ≤ b) : (1:ℚ)/b ≤ 1/a :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hb)

private theorem four_ordered (ha : 2 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hv : Valid {(r,a),(s,b),(t,c),(u,d)}) (hc : Covers {(r,a),(s,b),(t,c),(u,d)}) : False := by
  have hr : r < a := (hv _ (mem_insert_self _ _)).2
  have hs : s < b := (hv (s,b) (by simp)).2
  have ht : t < c := (hv (t,c) (by simp)).2
  have he : R {(r,a),(s,b),(t,c),(u,d)} = (1:ℚ)/a + (1/b + (1/c + 1/d)) := by
    rw [R,sum_insert (by simp; grind),sum_insert (by simp; grind),
      sum_insert (by simp; grind),sum_singleton]
  have hu := (proposition_2_3 hv hc).1
  rw [he] at hu
  have h₂ : a=2 := by
    by_contra hn
    linarith [recip (a := 3) (b := a) (by decide) (by omega),
      recip (a := 4) (b := b) (by decide) (by omega),
      recip (a := 5) (b := c) (by decide) (by omega),
      recip (a := 6) (b := d) (by decide) (by omega)]
  subst a
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆⟩ := small_gaps
  rcases lt_trichotomy b 4 with h|rfl|h
  · have hb : b=3 := by omega
    subst b
    have hc' : c ≤ 5 := by
      by_contra hn
      have h := overlap hv hc (mem_insert_self _ _) (s := s) (by simp)
      rw [he] at h
      linarith [recip (a := 6) (b := c) (by decide) (by omega),
        recip (a := 7) (b := d) (by decide) (by omega)]
    interval_cases c
    · exact no_last g₁ hr hs ht hcd hc
    · exact no_last g₂ hr hs ht hcd hc
  · have hc' : c ≤ 7 := by
      by_contra hn
      linarith [recip (a := 8) (b := c) (by decide) (by omega),
        recip (a := 9) (b := d) (by decide) (by omega)]
    interval_cases c
    · exact no_last g₃ hr hs ht hcd hc
    · exact no_last g₄ hr hs ht hcd hc
    · exact no_last g₅ hr hs ht hcd hc
  · have hd : d ≤ 7 := by
      by_contra hn
      linarith [recip (a := 5) (b := b) (by decide) (by omega),
        recip (a := 6) (b := c) (by decide) (by omega),
        recip (a := 8) (b := d) (by decide) (by omega)]
    have hb : b=5 := by omega
    have h₆ : c=6 := by omega
    subst b c
    exact no_last g₆ hr hs ht hcd hc


private theorem pop (h : Distinct S) (hc : S.card = n+1) :
    ∃ r a T, S = insert (r,a) T ∧ Distinct T ∧ T.card = n ∧ ∀ c ∈ T, a < c.2 := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨⟨r,a⟩,hr,hm⟩ := exists_min_image S Prod.snd hs
  refine ⟨r,a,S.erase (r,a),(insert_erase hr).symm,h.mono (erase_subset _ _),
    by rw [card_erase_of_mem hr,hc]; omega,?_⟩
  intro c hc
  obtain ⟨hn,ht⟩ := mem_erase.mp hc
  exact lt_of_le_of_ne (hm c ht) (fun he => hn (h ht hr he.symm))

private theorem no_four (hv : Valid S) (hd : Distinct S) (hc : Covers S) (hn : S.card = 4) : False := by
  obtain ⟨r,a,A,rfl,hA,h₁,ha⟩ := pop (n := 3) hd hn
  obtain ⟨s,b,B,rfl,hB,h₂,hb⟩ := pop (n := 2) hA h₁
  obtain ⟨t,c,C,rfl,hC,h₃,hc'⟩ := pop (n := 1) hB h₂
  obtain ⟨u,d,D,rfl,_,h₄,_⟩ := pop (n := 0) hC h₃
  have hD := card_eq_zero.mp h₄
  subst D
  exact four_ordered (hv _ (mem_insert_self _ _)).1
    (ha _ (mem_insert_self _ _)) (hb _ (mem_insert_self _ _)) (hc' _ (mem_insert_self _ _)) hv hc

private theorem no_short (hv : Valid S) (hd : Distinct S) (hc : Covers S)
    (hn : S.card + n = 4) : False := by
  induction n generalizing S with
  | zero => exact no_four hv hd hc hn
  | succ n ih =>
    let d := (0,period S+2)
    have ht (c : Class) (h : c ∈ S) : c.2 < d.2 := by
      have := Nat.le_of_dvd hv.period_pos (divides_period h)
      unfold d; simp only; omega
    have hne : d ∉ S := fun h => lt_irrefl _ (ht d h)
    apply ih (S := insert d S)
    · intro c h
      rcases mem_insert.mp h with rfl|h
      · simp [d]
      · exact hv _ h
    · intro c h e he heq
      rcases mem_insert.mp h with rfl|h <;> rcases mem_insert.mp he with rfl|he
      · rfl
      · exact ((ht e he).ne heq.symm).elim
      · exact ((ht c h).ne heq).elim
      · exact hd h he heq
    · exact fun x => (hc x).mono (subset_insert _ _)
    · rw [card_insert_of_notMem hne]; omega

theorem proposition_2_5_by_cases (hk : n ≤ 4) : ¬ Member n S := by
  rintro ⟨hv,hd,hk',hc,_⟩
  exact no_short (n := 4-n) hv hd hc (by omega)

end Early.Cover.Cases
