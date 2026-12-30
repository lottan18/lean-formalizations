import Early.Ramsey15Degrees

/-! The two-color pentagon, with prescribed starting vertex and orientation. -/
open Finset
namespace Early.Ramsey.FKR.Fifteen

variable {c : Graph} {x y v a u w d : W} {r b g : D}

lemma inner (hc : Good c) (hrb : r ≠ b) (hrg : r ≠ g) (hbg : b ≠ g)
    {z t : W} (hz : z ∈ star c x b) (ht : t ∈ star c x b) (hne : z ≠ t) :
    c z t = r ∨ c z t = g := by
  rcases colors r b g hrb hrg hbg (c z t) with h|h|h
  · exact .inl h
  · exact (avoid hc hz ht hne h).elim
  · exact .inr h

lemma two_each (hc : Good c) (hrb : r ≠ b) (hrg : r ≠ g) (hbg : b ≠ g)
    (size : (star c x b).card = 5) (hv : v ∈ star c x b) :
    (star c x b ∩ star c v r).card = 2 ∧ (star c x b ∩ star c v g).card = 2 := by
  have := pieces hc hrb.symm hbg hrg hv
  have := cross hc hrb.symm x v
  have := cross hc hbg x v
  omega

lemma line (hc : Good c) {z t l : W} (hzt : z ≠ t) (hzl : z ≠ l) (htl : t ≠ l)
    (et : c z t = r) (el : c z l = r) : c t l ≠ r :=
  avoid hc (mem_star.mpr ⟨hzt,et⟩) (mem_star.mpr ⟨hzl,el⟩) htl

lemma arrange (hc : Good c) (hrb : r ≠ b) (hrg : r ≠ g) (hbg : b ≠ g)
    (ha : a ∈ star c x b) (hd : d ∈ star c x b)
    (hu : u ∈ star c x b) (hw : w ∈ star c x b)
    (had : a ≠ d) (huw : u ≠ w) (hau : a ≠ u) (haw : a ≠ w)
    (hdu : d ≠ u) (hdw : d ≠ w) (ead : c a d = g) (euw : c u w = r) :
    (c a u = r ∧ c a w = g ∧ c d u = g ∧ c d w = r) ∨
    (c d u = r ∧ c d w = g ∧ c a u = g ∧ c a w = r) := by
  have aux : ∀ {s t}, s ∈ star c x b → t ∈ star c x b → s ≠ t →
      s ≠ u → s ≠ w → t ≠ u → t ≠ w → c s t = g → c s u = r →
      c s w = g ∧ c t u = g ∧ c t w = r := by
    intro s t hs ht hst hsu hsw htu htw est esu
    have esw := (inner hc hrb hrg hbg hs hw hsw).resolve_left
      (fun e => line hc hsu hsw huw esu e euw)
    have etw := (inner hc hrb hrg hbg ht hw htw).resolve_right
      (line hc hst hsw htw est esw)
    have etu := (inner hc hrb hrg hbg ht hu htu).resolve_left
      (fun e => line hc htu htw huw e etw euw)
    exact ⟨esw,etu,etw⟩
  rcases inner hc hrb hrg hbg ha hu hau with eau|eau
  · exact .inl ⟨eau,aux ha hd had hau haw hdu hdw ead eau⟩
  have edu := (inner hc hrb hrg hbg hd hu hdu).resolve_right
    (line hc had hau hdu ead eau)
  exact .inr ⟨edu,aux hd ha had.symm hdu hdw hau haw ((hc.symm d a).trans ead) edu⟩

def row (v a u w d : W) : ℕ → W
  | 0 => v
  | 1 => a
  | 2 => u
  | 3 => w
  | _ => d

lemma cases5 {i : ℕ} (hi : i < 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega

structure Ordered (c : Graph) (x y : W) (r b g : D) (n : ℕ) (f : ℕ → W) : Prop where
  mem : ∀ i, i < 5 → f i ∈ star c x b
  inj : ∀ i j, i < j → j < 5 → f i ≠ f j
  edges : ∀ i j, i < j → j < 5 →
    c (f i) (f j) = if j = i+1 ∨ j = i+4 then r else g
  marked : ∀ i, i < 5 → (f i ∈ star c y r ↔ i=0 ∨ i=2 ∧ n=2)

lemma ordered_row (hc : Good c) {n : ℕ}
    (hv : v ∈ star c x b) (ha : a ∈ star c x b) (hu : u ∈ star c x b)
    (hw : w ∈ star c x b) (hd : d ∈ star c x b)
    (hva : v ≠ a) (hvu : v ≠ u) (hvw : v ≠ w) (hvd : v ≠ d)
    (hau : a ≠ u) (haw : a ≠ w) (had : a ≠ d)
    (huw : u ≠ w) (hdu : d ≠ u) (hdw : d ≠ w)
    (eva : c v a = r) (evu : c v u = g) (evw : c v w = g) (evd : c v d = r)
    (ead : c a d = g) (euw : c u w = r)
    (es : c a u = r ∧ c a w = g ∧ c d u = g ∧ c d w = r)
    (mv : v ∈ star c y r) (mu : u ∈ star c y r ↔ n = 2) (mw : w ∉ star c y r) :
    Ordered c x y r b g n (row v a u w d) := by
  have ma : a ∉ star c y r := fun e => avoid hc mv e hva eva
  have md : d ∉ star c y r := fun e => avoid hc mv e hvd evd
  obtain ⟨eau,eaw,edu,edw⟩ := es
  have eud := (hc.symm u d).trans edu
  have ewd := (hc.symm w d).trans edw
  constructor
  · intro i hi
    rcases cases5 hi with rfl|rfl|rfl|rfl|rfl <;> simp only [row] <;> assumption
  · intro i j hij hj
    have hi := hij.trans hj
    rcases cases5 hj with rfl|rfl|rfl|rfl|rfl <;>
      rcases cases5 hi with rfl|rfl|rfl|rfl|rfl <;>
      first | omega | exact hva | exact hvu | exact hvw | exact hvd | exact hau | exact haw |
        exact had | exact huw | exact hdu.symm | exact hdw.symm
  · intro i j hij hj
    have hi := hij.trans hj
    rcases cases5 hj with rfl|rfl|rfl|rfl|rfl <;>
      rcases cases5 hi with rfl|rfl|rfl|rfl|rfl <;>
      first | omega | exact eva | exact evu | exact evw | exact evd | exact eau |
        exact eaw | exact ead | exact euw | exact eud | exact ewd
  · intro i hi
    rcases cases5 hi with rfl|rfl|rfl|rfl|rfl <;>
      simp only [row] <;> simp [mv,ma,mu,mw,md,-mem_star]

lemma choose_marks (hc : Good c) (hrb : r ≠ b) (hrg : r ≠ g) (hbg : b ≠ g)
    (size : (star c x b).card = 5)
    {n : ℕ} (marks : (star c x b ∩ star c y r).card = n) (hp : 0 < n) :
    ∃ v u w, v ∈ star c x b ∧ v ∈ star c y r ∧
      u ∈ star c x b ∩ star c v g ∧ w ∈ star c x b ∩ star c v g ∧
      u ≠ w ∧ (u ∈ star c y r ↔ n = 2) ∧ w ∉ star c y r := by
  obtain ⟨v,hv⟩ := card_pos.mp (hp.trans_eq marks.symm)
  obtain ⟨hv',mv⟩ := mem_inter.mp hv
  obtain ⟨u,w,huw,e⟩ := card_eq_two.mp (two_each hc hrb hrg hbg size hv').2
  have hu : u ∈ star c x b ∩ star c v g := by rw [e]; simp
  have hw : w ∈ star c x b ∩ star c v g := by rw [e]; simp
  have ⟨hu',hgu⟩ := mem_inter.mp hu
  have ⟨hw',hgw⟩ := mem_inter.mp hw
  have euw := (inner hc hrb hrg hbg hu' hw' huw).resolve_right (avoid hc hgu hgw huw)
  have h2 : n ≤ 2 := marks.symm.trans_le (cross hc hrb.symm x y)
  have iff2 : n = 2 ↔ u ∈ star c y r ∨ w ∈ star c y r := by
    constructor
    · intro hn
      obtain ⟨t,ht,hnt⟩ := exists_mem_notMem_of_card_lt_card (s := {v})
        (show ({v} : Finset W).card < (star c x b ∩ star c y r).card by
          rw [card_singleton,marks,hn]; decide)
      obtain ⟨ht',mt⟩ := mem_inter.mp ht
      have hvt : v ≠ t := Ne.symm (show t ≠ v by simpa using hnt)
      have evt := (inner hc hrb hrg hbg hv' ht' hvt).resolve_left (avoid hc mv mt hvt)
      have ht'' : t ∈ star c x b ∩ star c v g := mem_inter.mpr ⟨ht',mem_star.mpr ⟨hvt,evt⟩⟩
      rw [e,mem_insert,mem_singleton] at ht''
      rcases ht'' with rfl|rfl
      · exact .inl mt
      · exact .inr mt
    · intro h
      have hh : 1 < (star c x b ∩ star c y r).card := by
        rw [one_lt_card_iff]
        rcases h with h|h
        · exact ⟨v,u,hv,mem_inter.mpr ⟨hu',h⟩,(mem_star.mp hgu).1⟩
        · exact ⟨v,w,hv,mem_inter.mpr ⟨hw',h⟩,(mem_star.mp hgw).1⟩
      omega
  by_cases m : w ∈ star c y r
  · exact ⟨v,w,u,hv',mv,hw,hu,huw.symm,iff_of_true m (iff2.mpr (.inr m)),
      fun hm => avoid hc hm m huw euw⟩
  exact ⟨v,u,w,hv',mv,hu,hw,huw,by simp only [iff2,m,or_false],m⟩

theorem pentagon (hc : Good c) (hrb : r ≠ b) (hrg : r ≠ g) (hbg : b ≠ g)
    (size : (star c x b).card = 5) {n : ℕ}
    (marks : (star c x b ∩ star c y r).card = n) (hp : 0 < n) :
    ∃ f, Ordered c x y r b g n f := by
  obtain ⟨v,u,w,hv,mv,hu',hw',huw,mu,mw⟩ := choose_marks hc hrb hrg hbg size marks hp
  obtain ⟨hu,hgu⟩ := mem_inter.mp hu'
  obtain ⟨hw,hgw⟩ := mem_inter.mp hw'
  obtain ⟨hvu,evu⟩ := mem_star.mp hgu
  obtain ⟨hvw,evw⟩ := mem_star.mp hgw
  obtain ⟨a,d,had,e⟩ := card_eq_two.mp (two_each hc hrb hrg hbg size hv).1
  have ⟨ha,hra⟩ := mem_inter.mp (show a ∈ star c x b ∩ star c v r by rw [e]; simp)
  have ⟨hd,hrd⟩ := mem_inter.mp (show d ∈ star c x b ∩ star c v r by rw [e]; simp)
  obtain ⟨hva,eva⟩ := mem_star.mp hra
  obtain ⟨hvd,evd⟩ := mem_star.mp hrd
  have sep : ∀ {s t}, c v s = r → c v t = g → s ≠ t := by
    rintro s _ h₁ h₂ rfl
    exact hrg (h₁.symm.trans h₂)
  have hau := sep eva evu
  have haw := sep eva evw
  have hdu := sep evd evu
  have hdw := sep evd evw
  have ead := (inner hc hrb hrg hbg ha hd had).resolve_left (avoid hc hra hrd had)
  have euw := (inner hc hrb hrg hbg hu hw huw).resolve_right (avoid hc hgu hgw huw)
  rcases arrange hc hrb hrg hbg ha hd hu hw had huw hau haw hdu hdw ead euw with h | h
  · exact ⟨_,ordered_row hc hv ha hu hw hd hva hvu hvw hvd hau haw had huw hdu hdw
      eva evu evw evd ead euw h mv mu mw⟩
  exact ⟨_,ordered_row hc hv hd hu hw ha hvd hvu hvw hva hdu hdw had.symm huw hau haw
    evd evu evw eva ((hc.symm d a).trans ead) euw h mv mu mw⟩

end Early.Ramsey.FKR.Fifteen
