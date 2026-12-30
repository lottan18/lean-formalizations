import Early.Ramsey62K16Frame
import Early.Ramsey62K16Scan

/-! Every row extracted from a genuine coloring occurs in the
appropriate list. This also justifies the column test on A × B. -/
open Finset
namespace Early.Ramsey.FKR.K16

variable {c : Coloring} {s i j k : D} {x y : P}

lemma legal_row (h : Good c) (p : Pentagon c x i j k)
    (hy : y ∈ nb c s x) (hs : s ≠ i) :
    legal s j k (tab fun u => c y (p.vertex u)) := by
  have hne (u) : y ≠ p.vertex u := block_disjoint hy (p.mem u) hs
  constructor
  · simp only [tab_get]
    have he : (univ.filter fun u => c y (p.vertex u)=s).image p.vertex =
        nb c s y ∩ nb c i x := by
      apply Finset.ext
      intro z
      constructor
      · rintro hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        exact mem_inter.mpr ⟨mem_nb.mpr ⟨hne u,(mem_filter.mp hu).2⟩,p.mem u⟩
      · intro hz
        obtain ⟨hz,hz'⟩ := mem_inter.mp hz
        rw [←p.image h] at hz'
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz'
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,(mem_nb.mp hz).2⟩,rfl⟩
    rw [←card_image_of_injective _ p.inj,he]
    exact cross_degree h (flip h hy) hs
  · intro u v huv
    rw [tab_get,tab_get,←p.color u v huv]
    exact h.mono (hne u) (hne v) (p.inj.ne huv)

lemma safe_true {z : D} {u v : Word}
    (h : ∀ i, u.get i=z → v.get i ≠ z) : safe z u v = true := by
  apply five_true
  intro i
  by_cases hi : u.get i=z
  · simp [h i hi]
  · simp [hi]

lemma rows_safe (h : Good c) (p : Pentagon c x i j k)
    {i' j' k' : D} (q : Pentagon c x i' j' k') (hne : i ≠ i')
    {a b : I} (hab : a ≠ b) :
    safe (edge j k a b) (tab fun t => c (p.vertex a) (q.vertex t))
      (tab fun t => c (p.vertex b) (q.vertex t)) = true := by
  apply safe_true
  intro t
  rw [tab_get,tab_get,←p.color a b hab]
  intro he hf
  exact h.mono (p.inj.ne hab) (block_disjoint (p.mem a) (q.mem t) hne)
    (block_disjoint (p.mem b) (q.mem t) hne) he.symm hf.symm

variable (F : Frame c x)

def Frame.ab (i : I) := tab fun j => c (F.A.vertex i) (F.B.vertex j)
def Frame.ca (i : I) := tab fun j => c (F.C.vertex i) (F.A.vertex j)
def Frame.cb (i : I) := tab fun j => c (F.C.vertex i) (F.B.vertex j)
def Frame.cd (i : I) : Duo := (F.ca i,F.cb i)

lemma Frame.matrix (h : Good c) : tab F.ab ∈ matrices := by
  apply List.mem_filter.mpr
  constructor
  · apply mem_paths
    · intro i
      have hw : F.ab i ∈ rowsAB := rowAB _ _ _ _ _
        (legal_row h F.B (F.A.mem i) (by decide))
      unfold firstRows
      split
      · subst i
        exact List.mem_filter.mpr ⟨hw,Bool.and_eq_true_iff.mpr
          ⟨beq_iff_eq.mpr F.ab0,beq_iff_eq.mpr F.ab1⟩⟩
      · exact hw
    · intro i t hit
      exact rows_safe h F.A F.B (by decide) hit
  · apply five_true
    intro j
    have ht := (legal_row h F.A (F.B.mem j) (by decide)).1
    have he : (fun i => ((tab F.ab).get i).get j) = (fun i => c (F.B.vertex j) (F.A.vertex i)) := by
      funext i
      rw [tab_get,Frame.ab,tab_get,h.symm]
    rw [he]
    exact two_true _ _ _ _ _ ht

lemma Frame.choice (h : Good c) (i : I) : F.cd i ∈ choices (tab F.ab) := by
  have hu : F.ca i ∈ rowsCA := rowCA _ _ _ _ _
    (legal_row h F.A (F.C.mem i) (by decide))
  have hv : F.cb i ∈ rowsCB := rowCB _ _ _ _ _
    (legal_row h F.B (F.C.mem i) (by decide))
  refine List.mem_flatMap.mpr ⟨F.ca i,hu,List.mem_map.mpr ⟨F.cb i,
    List.mem_filter.mpr ⟨hv,?_⟩,rfl⟩⟩
  apply five_true
  intro j
  apply safe_true
  intro k
  simp only [Frame.ca,Frame.cb,Frame.ab,tab_get]
  intro he hf
  exact h.mono (block_disjoint (F.C.mem i) (F.A.mem j) (by decide))
    (block_disjoint (F.C.mem i) (F.B.mem k) (by decide))
    (block_disjoint (F.A.mem j) (F.B.mem k) (by decide)) hf.symm he.symm

lemma Frame.mem (h : Good c) : (tab F.ab,tab F.cd) ∈ catalog := by
  refine List.mem_flatMap.mpr ⟨_,F.matrix h,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  apply mem_paths
  · intro i
    unfold secondRows
    split
    · next hi =>
      apply List.mem_filter.mpr
      refine ⟨F.choice h i,beq_iff_eq.mpr ?_⟩
      have h₀ : i=0 ∨ i=1 := by
        rcases show i.val=0 ∨ i.val=1 by omega with e|e
        · exact Or.inl (Fin.ext e)
        · exact Or.inr (Fin.ext e)
      rcases h₀ with rfl|rfl
      · exact (h.symm _ _).trans F.ac0
      · exact (h.symm _ _).trans F.ac1
    · exact F.choice h i
  · intro i j hij
    exact Bool.and_eq_true_iff.mpr ⟨rows_safe h F.C F.A (by decide) hij,
      rows_safe h F.C F.B (by decide) hij⟩

end Early.Ramsey.FKR.K16
