import Early.CoverEnumeration

/-! Soundness of the last, residue-level search in §3. -/
open Finset
namespace Early.Cover

variable {S : System} {c d : Class} {L : Code} {I ms : List ℕ} {M m : ℕ} {G : List Code}

theorem no_containment (hc : Covers S) (hi : Irredundant S)
    (h : c ∈ S) (h' : d ∈ S) (hne : c ≠ d) : containsClass c d = false := by
  by_contra! hbad
  simp [containsClass] at hbad
  apply hi d h'
  intro x
  obtain ⟨b,hb,he⟩ := hc x
  by_cases hbd : b=d
  · subst b
    refine ⟨c,mem_erase.mpr ⟨hne,h⟩,?_⟩
    unfold Meets at *
    rw [←Nat.mod_mod_of_dvd x hbad.1,he,hbad.2]
  · exact ⟨b,mem_erase.mpr ⟨hbd,hb⟩,he⟩

structure Stage (S : System) (M : ℕ) (ms : List ℕ) (L : Code) (I : List ℕ) : Prop where
  chosen : ∀ c ∈ L, c ∈ S
  todo : ∀ c ∈ S, c ∉ L → c.2 ∈ ms
  existsClass : ∀ m ∈ ms, ∃ c ∈ S, c.2 = m
  newClass : ∀ c ∈ L, c.2 ∉ ms
  unique : ms.Nodup
  sparse : I.Nodup
  openAt : ∀ x ∈ I, x < M ∧ ∀ c ∈ L, ¬ Meets x c

theorem Stage.bound (h : Stage S M ms L I) (hv : Valid S)
    (hc : Covers S) (hd : Distinct S) (hm : divides S M) :
    I.length ≤ remaining M ms := by
  let T := S \ L.toFinset
  let F := fun c => (range M).filter (fun x => Meets x c)
  have ht : T ⊆ S := sdiff_subset
  have he : I.toFinset ⊆ T.biUnion F := by
    intro x hx
    have ho := h.openAt x (List.mem_toFinset.mp hx)
    obtain ⟨c,hc,he⟩ := hc x
    exact mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨hc,
      fun hu => ho.2 c (List.mem_toFinset.mp hu) he⟩,mem_filter.mpr ⟨mem_range.mpr ho.1,he⟩⟩
  have hu : T.image Prod.snd ⊆ ms.toFinset := by
    intro m hm
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hm
    exact List.mem_toFinset.mpr (h.todo _ (ht hc) (fun hh =>
      (mem_sdiff.mp hc).2 (List.mem_toFinset.mpr hh)))
  rw [←List.toFinset_card_of_nodup h.sparse,remaining,←List.sum_toFinset _ h.unique]
  refine ((card_le_card he).trans card_biUnion_le).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset hu)
  rw [sum_image (hd.mono ht)]
  exact le_of_eq (sum_congr rfl fun c hc =>
    class_card (by have := hv _ (ht hc); omega) (hv _ (ht hc)).2 (hm _ (ht hc)))

theorem Stage.next (h : Stage S M (m::ms) L I) (hd : Distinct S)
    (hc : c ∈ S) (he : c.2=m) :
    Stage S M ms (c::L) (I.filter fun x => x%m != c.1) := by
  obtain ⟨hn,hu⟩ := List.nodup_cons.mp h.unique
  refine ⟨?_,?_,fun n hn => h.existsClass _ (List.mem_cons_of_mem _ hn),?_,hu,
    h.sparse.filter _,?_⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl|ht
    · exact hc
    · exact h.chosen _ ht
  · intro d hds hdt
    have ht := h.todo d hds (fun hu => hdt (List.mem_cons_of_mem _ hu))
    exact (List.mem_cons.mp ht).resolve_left (fun hh =>
      hdt (List.mem_cons.mpr (Or.inl (hd hds hc (hh.trans he.symm)))))
  · intro d ht
    rcases List.mem_cons.mp ht with rfl|ht
    · rwa [he]
    · exact fun hu => h.newClass d ht (List.mem_cons_of_mem _ hu)
  · intro x hx
    obtain ⟨hx,hx'⟩ := List.mem_filter.mp hx
    refine ⟨(h.openAt _ hx).1,fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl|ht
    · simpa [Meets,he] using hx'
    · exact (h.openAt _ hx).2 d ht

theorem Stage.complete (h : Stage S M ms L I) (hv : Valid S)
    (hc : Covers S) (hd : Distinct S) (hm : divides S M) (hi : Irredundant S)
    (he : enumerate M G ms L I) : ∃ R ∈ G, S = R.toFinset := by
  induction ms generalizing L I with
  | nil =>
    have hz := h.bound hv hc hd hm
    have hu : I = [] := by simpa [remaining] using hz
    have hl : S = L.toFinset := by
      ext c
      rw [List.mem_toFinset]
      exact ⟨fun hc => by by_contra hn; simpa using h.todo c hc hn, h.chosen c⟩
    exact ⟨L,by simpa [hu,enumerate] using he,hl⟩
  | cons m ms ih =>
    have hlen := h.bound hv hc hd hm
    obtain ⟨⟨r,m'⟩,hcs,hc'⟩ := h.existsClass m (List.mem_cons_self ..)
    change m'=m at hc'
    subst m'
    have hcomp : compatible L (r,m) := by
      apply List.all_eq_true.mpr
      intro d ht
      have hn : d ≠ (r,m) := by
        intro hh
        subst d
        exact h.newClass _ ht (List.mem_cons_self ..)
      rw [no_containment hc hi hcs (h.chosen d ht) hn.symm,
        no_containment hc hi (h.chosen d ht) hcs hn]
      rfl
    rw [enumerate,if_neg (not_lt_of_ge hlen)] at he
    have hnext := List.all_eq_true.mp he r (List.mem_range.mpr (hv _ hcs).2)
    rw [if_pos hcomp] at hnext
    exact ih (h.next hd hcs rfl) hnext

end Early.Cover
