import Early.Ramsey15Pentagon
import Early.Ramsey15Clauses

/-! Order the neighbors of a deficient vertex. A second deficient vertex on
an edge of this color would yield a coloring satisfying the fixed clauses. -/
open Finset
namespace Early.Ramsey.FKR.Fifteen

variable {c : Graph} {x y : W} {r b g : D}

structure Start (c : Graph) (x y : W) (r : D) (f : ℕ → W) : Prop where
  zero : f 0 = x
  one : f 1 = y
  mem : ∀ i, 0 < i → i < 5 → f i ∈ star c x r
  inj : ∀ i j, i < j → j < 5 → f i ≠ f j

lemma initial_row (hy : y ∈ star c x r) (size : (star c x r).card = 4) :
    ∃ f, Start c x y r f := by
  have e : ((star c x r).erase y).card = 3 := by rw [card_erase_of_mem hy,size]
  obtain ⟨a,u,d,hau,had,hud,he⟩ := card_eq_three.mp e
  obtain ⟨hay,ha⟩ := mem_erase.mp (show a ∈ (star c x r).erase y by rw [he]; simp)
  obtain ⟨huy,hu⟩ := mem_erase.mp (show u ∈ (star c x r).erase y by rw [he]; simp)
  obtain ⟨hdy,hd⟩ := mem_erase.mp (show d ∈ (star c x r).erase y by rw [he]; simp)
  refine ⟨row x y a u d,rfl,rfl,?_,?_⟩
  · intro i hlo hi
    rcases cases5 hi with rfl|rfl|rfl|rfl|rfl <;> first | omega | exact hy | exact ha | exact hu | exact hd
  · intro i j hij hj
    have hi := hij.trans hj
    rcases cases5 hj with rfl|rfl|rfl|rfl|rfl <;>
      rcases cases5 hi with rfl|rfl|rfl|rfl|rfl <;>
      first | omega | exact (mem_star.mp hy).1 | exact (mem_star.mp ha).1 |
        exact (mem_star.mp hu).1 | exact (mem_star.mp hd).1 |
        exact hay.symm | exact huy.symm | exact hdy.symm | exact hau | exact had | exact hud

def layout (f s t : ℕ → W) (i : ℕ) :=
  if i < 5 then f i else if i < 10 then s (i-5) else t (i-10)

lemma other {i : ℕ} (hi : 0 < i) (hj : i < 15)
    {f s t : ℕ → W} (hf : Start c x y r f)
    (hs : Ordered c x y r b g 1 s) (ht : Ordered c x y r g b 2 t) :
    x ≠ layout f s t i ∧
      c x (layout f s t i) = if i < 5 then r else if i < 10 then b else g := by
  unfold layout
  split
  · exact mem_star.mp (hf.mem _ hi ‹_›)
  split
  · exact mem_star.mp (hs.mem _ (by omega))
  exact mem_star.mp (ht.mem _ (by omega))

def recode (r b : D) (d : D) : D := if d = r then 0 else if d = b then 1 else 2

lemma recode_inj : ∀ r b : D, r ≠ b → ∀ d e, recode r b d = recode r b e → d = e :=
  by decide +kernel

lemma build (hc : Good c) (hrb : r ≠ b) (hrg : r ≠ g) (hbg : b ≠ g)
    {f s t : ℕ → W} (hf : Start c x y r f)
    (hs : Ordered c x y r b g 1 s) (ht : Ordered c x y r g b 2 t) :
    ∃ p : Paint, Fixed p := by
  let l := layout f s t
  let p : Paint := fun i j => recode r b (c (l i) (l j))
  have l0 : l 0 = x := hf.zero
  have l1 : l 1 = y := hf.one
  have f₀ (j : ℕ) (hj : 0 < j) (hj' : j < 15) : (p 0 j).val = j / 5 := by
    change (recode r b (c (l 0) (layout f s t j))).val = _
    rw [l0,(other hj hj' hf hs ht).2]
    split
    · simp [recode]; omega
    split
    · simp [recode,hrb.symm]; omega
    · simp [recode,hrg.symm,hbg.symm]; omega
  have distinct (i j : ℕ) (hij : i < j) (hj : j < 15) : l i ≠ l j := by
    by_cases iz : i = 0
    · subst i
      rw [l0]
      exact (other hij hj hf hs ht).1
    intro he
    have ee : i/5 = j/5 := by
      rw [← f₀ i (by omega) (by omega), ← f₀ j (by omega) hj]
      change (recode r b (c (l 0) (l i))).val = (recode r b (c (l 0) (l j))).val
      rw [he]
    change layout f s t i = layout f s t j at he
    by_cases h : j < 5
    · simp only [layout,if_pos h,if_pos (hij.trans h)] at he
      exact hf.inj i j hij h he
    by_cases h' : j < 10
    · simp only [layout,if_neg h,if_neg (by omega : ¬ i < 5),if_pos h',if_pos (hij.trans h')] at he
      exact hs.inj (i-5) (j-5) (by omega) (by omega) he
    simp only [layout,if_neg h,if_neg (by omega : ¬ i < 5),if_neg h',
      if_neg (by omega : ¬ i < 10)] at he
    exact ht.inj (i-10) (j-10) (by omega) (by omega) he
  refine ⟨p,?_,f₀,?_,?_,?_⟩
  · intro i j k hij hjk hk e e'
    exact hc.mono (distinct i j hij (hjk.trans hk)) (distinct i k (hij.trans hjk) hk)
      (distinct j k hjk hk) (recode_inj r b hrb _ _ e) (recode_inj r b hrb _ _ e')
  · intro i j hij hj
    have lb (i : ℕ) (hi : i < 5) : l (5+i) = s i := by
      simp [l,layout,show 5+i < 10 by omega]
    change (recode r b (c (l (5+i)) (l (5+j)))).val = _
    rw [lb i (by omega),lb j hj,hs.edges i j hij hj]
    unfold cycleColor
    split <;> simp [recode,hrg.symm,hbg.symm]
  · intro i j hij hj
    have lg (i : ℕ) : l (10+i) = t i := by
      simp [l,layout,show ¬ 10+i < 5 by omega]
    change (recode r b (c (l (10+i)) (l (10+j)))).val = _
    rw [lg,lg,ht.edges i j hij hj]
    unfold cycleColor
    split <;> simp [recode,hrb.symm]
  · intro j hj hj'
    have e : (p 1 j).val = 0 ↔ l j ∈ star c y r := by
      have hne : y ≠ l j := l1 ▸ distinct 1 j (by omega) hj'
      change (recode r b (c (l 1) (l j))).val = 0 ↔ _
      rw [l1,mem_star,and_iff_right hne]
      unfold recode
      split
      · simp [*]
      · split <;> simp [*,hrb.symm]
    rw [e]
    unfold red
    by_cases h : j < 5
    · have hn := avoid hc (hf.mem 1 (by decide) (by decide)) (hf.mem j (by omega) h)
        (hf.inj 1 j (by omega) h)
      rw [hf.one] at hn
      simp only [l,layout,if_pos h,mem_star,hn,and_false]
      rw [false_iff]
      omega
    by_cases h' : j < 10
    · simp only [l,layout,if_neg h,if_pos h',hs.marked _ (by omega : j-5 < 5)]
      omega
    simp only [l,layout,if_neg h,if_neg h',ht.marked _ (by omega : j-10 < 5)]
    simp only [and_true]
    omega

end Early.Ramsey.FKR.Fifteen
