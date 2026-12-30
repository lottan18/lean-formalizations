import Early.Ramsey62Search

/-! All the pullbacks used by a host coloring agree, and the color
of the third edge prevents a monochromatic triangle. -/

namespace Early.Ramsey.FKR.Code

variable {c : Host} {i : C} {x y : V} {φ : D ↪ C} {t u : Bool}
    {L : Chart c i x φ t} {R : Chart c i y φ u} {m : Layout} {j : D}
    {r : P × P} {e f : Edge} {es fs : Edges}

def Holds (L : Chart c i x φ t) (R : Chart c i y φ u) (e : Edge) :=
  L.v e.a ≠ R.v e.b ∧ c (L.v e.a) (R.v e.b) = paint i φ e.d

def Correct (L : Chart c i x φ t) (R : Chart c i y φ u) (es : Edges) :=
  ∀ e ∈ es, Holds L R e

lemma correct_pull {w} (hs : Seen L R r j w) : Correct L R (pull t u m r j w) := by
  intro e he
  obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp he
  dsimp only at hz
  split at hz
  · contradiction
  rename_i hn
  cases Option.some.inj hz
  exact ⟨fun h => hn ((hs _ _).1.mpr h),(hs _ _).2 hn⟩

lemma agree_true (h : Good c) (he : Holds L R e) (hf : Holds L R f) :
    agree t u e f = true := by
  obtain ⟨ne,ee⟩ := he
  obtain ⟨nf,ef⟩ := hf
  unfold agree
  by_cases ha : e.a = f.a
  · rw [if_pos ha]
    rw [← ha] at nf ef
    by_cases hb : e.b = f.b
    · rw [if_pos hb,beq_iff_eq]
      rw [← hb] at ef
      exact paint_inj L.colors (ee.symm.trans ef)
    rw [if_neg hb]
    simp only [Bool.or_eq_true,bne_iff_ne]
    by_cases hd : e.d = f.d
    · rw [← hd] at ef
      right
      intro h'
      have h₁ := h.mono ne nf (R.inj.ne hb) (ee.trans ef.symm)
      apply h₁
      rw [ee,h',paint_cast,R.edge _ _ hb]
    exact .inl hd
  rw [if_neg ha]
  by_cases hb : e.b = f.b
  · rw [if_pos hb]
    rw [← hb] at nf ef
    simp only [Bool.or_eq_true,bne_iff_ne]
    by_cases hd : e.d = f.d
    · rw [← hd] at ef
      right
      intro h'
      rw [h.symm] at ee ef
      have h₁ := h.mono ne.symm nf.symm (L.inj.ne ha) (ee.trans ef.symm)
      apply h₁
      rw [ee,h',paint_cast,L.edge _ _ ha]
    exact .inl hd
  rw [if_neg hb]

lemma Correct.compat (he : Correct L R es) (hf : Correct L R fs) (h : Good c) :
    compatible t u es fs = true :=
  List.all_eq_true.mpr fun e he' => List.all_eq_true.mpr fun f hf' =>
    agree_true h (he e he') (hf f hf')

lemma Correct.append (he : Correct L R es) (hf : Correct L R fs) :
    Correct L R (es ++ fs) := by
  intro e h
  exact (List.mem_append.mp h).elim (he _) (hf _)

lemma matched {p q : P} (h : Good c) (hc : Catalog c) (hm : Realizes L R m)
    (hr : (p,q) ∈ m) (hj : 15 ≤ deg c (φ j) (L.v p)) :
    ∃ n ∈ choices t u m (p,q) j,
      (isT n = true → Twisted c (φ j) (L.v p)) ∧
      Correct L R (pull t u m (p,q) j (readWord n)) := by
  obtain ⟨d,hd,w,hw,hs⟩ := hc.seen ((hm p q).mp hr) hj
  obtain ⟨n,hn⟩ := represented hw
  exact ⟨n,choices_spec h hm hs hn, fun ht => hd (hn.2.1.symm.trans ht),by
    rw [hn.2.2.1]
    exact correct_pull hs⟩

def Works (L : Chart c i x φ t) (R : Chart c i y φ u) (a : List Edges) :=
  ∃ e ∈ a, Correct L R e

lemma works_two (h : Good c) (hc : Catalog c) (hm : Realizes L R m) (hr : r ∈ m) :
    Two fun j => Works L R (options t u m r j) := by
  apply (h.two_large L r.1).imp
  intro j hj
  obtain ⟨n,hn,_,he⟩ := matched h hc hm (p:=r.1) (q:=r.2) hr hj
  exact ⟨_,List.mem_map.mpr ⟨n,hn,rfl⟩,he⟩

lemma Works.combine {a b : List Edges} (ha : Works L R a) (hb : Works L R b) :
    Works L R (Code.combine a b) := by
  obtain ⟨e,he,h₁⟩ := ha
  obtain ⟨f,hf,h₂⟩ := hb
  exact ⟨e ++ f,List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨f,hf,rfl⟩⟩,h₁.append h₂⟩

lemma works_row (h : Good c) (hc : Catalog c) (hm : Realizes L R m) (hr : r ∈ m) :
    Works L R (row t u m r) := by
  rcases works_two h hc hm hr with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨e,he,hf⟩ := ha.combine hb
    exact ⟨e,List.mem_append.mpr (.inl (List.mem_append.mpr (.inl he))),hf⟩
  · obtain ⟨e,he,hf⟩ := ha.combine hb
    exact ⟨e,List.mem_append.mpr (.inl (List.mem_append.mpr (.inr he))),hf⟩
  obtain ⟨e,he,hf⟩ := ha.combine hb
  exact ⟨e,List.mem_append.mpr (.inr he),hf⟩

lemma search_sound (h : Good c) (hc : Catalog c) (hm : Realizes L R m)
    {g : Layout} (hg : ∀ r ∈ g, r ∈ m) (hs : Correct L R es) :
    search t u m g es = true := by
  induction g generalizing es with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨e,he,hf⟩ := works_row h hc hm (hg r (List.mem_cons_self))
    rw [search]
    exact List.any_eq_true.mpr ⟨e,he,Bool.and_eq_true_iff.mpr
      ⟨hf.compat hs h,ih (fun a ha => hg a (List.mem_cons_of_mem _ ha)) (hf.append hs)⟩⟩

lemma admits_true (h : Good c) (hc : Catalog c) (hm : Realizes L R m)
    (hs : Correct L R es) (hr : r ∈ m) : admits t u m es r = true := by
  have hu := (works_two h hc hm hr).imp
    (g:=fun j => ((options t u m r j).any (compatible t u es)) = true) (by
      rintro j ⟨e,he,hf⟩
      exact List.any_eq_true.mpr ⟨e,he,hs.compat hf h⟩)
  simpa only [admits,Bool.or_eq_true,Bool.and_eq_true,or_assoc,Two] using hu

lemma checked_implies (h : Good c) (hc : Catalog c) (hm : Realizes L R m) (g : Layout)
    (hg : check t u m g = true) : survives t u m = true := by
  unfold check at hg
  split at hg
  · exact hg
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hg
  have h' : ∀ r ∈ g, r ∈ m :=
    fun r hr => of_decide_eq_true (List.all_eq_true.mp h₁ _ hr)
  have he := search_sound h hc hm h' (show Correct L R [] by simp [Correct])
  rw [he] at h₂
  contradiction

lemma low_missing (h : Good c) (hc : Catalog c) (hm : Realizes L R m)
    (hs : survives t u m = true) {p q : P} (hr : (p,q) ∈ m) :
    deg c (φ 2) (L.v p) ≤ 14 := by
  by_contra! hj
  obtain ⟨n,hn,_,he⟩ := matched h hc hm hr (j:=2) hj
  have h₁ := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2 _ hr)).2
  have h₂ : pull t u m (p,q) 2 (readWord n) ∈ options t u m (p,q) 2 :=
    List.mem_map.mpr ⟨n,hn,rfl⟩
  have hz := List.all_eq_true.mp h₁ _ h₂
  rw [show m.all (admits t u m (pull t u m (p,q) 2 (readWord n))) = true from
    List.all_eq_true.mpr (fun _ ha => admits_true h hc hm he ha)] at hz
  contradiction

lemma twisted_remaining (h : Good c) (hc : Catalog c) (hm : Realizes L R m)
    (hs : survives t u m = true) {p q : P} (hr : (p,q) ∈ m) (hj : j = 0 ∨ j = 1) :
    Twisted c (φ j) (L.v p) := by
  have hd : 15 ≤ deg c (φ j) (L.v p) := by
    by_contra! hn
    have hn' := φ.injective (h.low_unique (Nat.le_of_lt_succ hn) (low_missing h hc hm hs hr))
    rcases hj with rfl|rfl <;> revert hn' <;> decide
  obtain ⟨n,hn,ht,_⟩ := matched h hc hm hr hd
  have hp := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hs).2 _ hr)).1
  rcases hj with rfl|rfl
  · exact ht (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).1 n hn)
  exact ht (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp).2 n hn)

end Early.Ramsey.FKR.Code
