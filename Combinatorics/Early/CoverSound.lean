import Early.CoverSeparate
import Early.CoverComplete

/-! Correctness of grouping by supports. A census is a list of
nonempty groups. Within each group all supports agree and no two
systems are affine-equivalent. Different groups have different
supports. -/
open Finset
namespace Early.Cover.Table

def support (C : Code) := C.toFinset.image Prod.snd

structure Census (R : Code → Prop) (gs : List (List Code)) : Prop where
  nonempty : ∀ g ∈ gs, g ≠ []
  correct : ∀ g ∈ gs, ∀ C ∈ g, R C
  constant : ∀ g ∈ gs, ∀ C ∈ g, ∀ D ∈ g, support C = support D
  inequivalent : ∀ g ∈ gs, g.Pairwise (fun C D => ¬ Equivalent C.toFinset D.toFinset)
  distinct : gs.Pairwise (fun g h => ∀ C ∈ g, ∀ D ∈ h, support C ≠ support D)

def Solves (M k : ℕ) (L : Finset ℕ) (ms : List ℕ) (C : Code) : Prop :=
  Member (L.card + k) C.toFinset ∧ period C.toFinset = M ∧
    (∃ c ∈ C.toFinset, ¬ 2 ∣ c.2) ∧ L ⊆ support C ∧ support C ⊆ L ∪ ms.toFinset

variable {R R' R'' : Code → Prop} {gs hs : List (List Code)}
  {M m k : ℕ} {L : Finset ℕ} {ms : List ℕ} {ss : List Node}

theorem Census.empty : Census R [] := by constructor <;> simp

theorem Census.mono (h : Census R gs) (hr : ∀ C, R C → R' C) : Census R' gs :=
  ⟨h.nonempty,fun g hg C hc => hr C (h.correct g hg C hc),h.constant,h.inequivalent,h.distinct⟩

theorem Census.join (h : Census R gs) (h' : Census R' hs)
    (hl : ∀ C, R C → R'' C) (hr : ∀ C, R' C → R'' C)
    (hd : ∀ C D, R C → R' D → support C ≠ support D) : Census R'' (gs ++ hs) := by
  refine ⟨?_,?_,?_,?_,List.pairwise_append.mpr ⟨h.distinct,h'.distinct,?_⟩⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (h.nonempty g) (h'.nonempty g)
  · intro g hg
    exact (List.mem_append.mp hg).elim ((h.mono hl).correct g) ((h'.mono hr).correct g)
  · intro g hg
    exact (List.mem_append.mp hg).elim (h.constant g) (h'.constant g)
  · intro g hg
    exact (List.mem_append.mp hg).elim (h.inequivalent g) (h'.inequivalent g)
  · intro g hg j hj C hc D hd'
    exact hd C D (h.correct g hg C hc) (h'.correct j hj D hd')

theorem Bundle.done (h : Bundle M L ss) (hm : 0 < M) (ms : List ℕ) :
    Census (Solves M 0 L ms) (search M ms 0 ss) := by
  rw [search]
  split
  · exact Census.empty
  rename_i hn
  have hu := h.filter (Table.done M)
  have hs (s) (hs : s ∈ ss.filter (Table.done M)) :=
    ((hu.well s hs).finished hm).mp (List.mem_filter.mp hs).2
  constructor
  · simpa [List.isEmpty_iff] using hn
  · intro g hg C hc
    obtain rfl := List.mem_singleton.mp hg
    obtain ⟨s,ht,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hp,hh,ho⟩ := hs s ht
    have hc' : L.card+0 = s.sys.card := by
      rw [←hu.support s ht,card_image_of_injOn (hu.well s ht).distinct,Nat.add_zero]
    have he : Table.support s.prefixRev = L := hu.support s ht
    exact ⟨hc'.symm ▸ hh,hp,ho,he.ge,he.le.trans subset_union_left⟩
  · intro g hg C hc D hd
    obtain rfl := List.mem_singleton.mp hg
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
    exact (hu.support s hs).trans (hu.support t ht).symm
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    apply List.pairwise_map.mpr
    refine hu.separate.imp_of_mem ?_
    rintro s t hs' _ hne ⟨a,b,n,ha,he⟩
    exact hne ⟨a,n,⟨b,by rw [←(hs s hs').1]; exact ha⟩,he⟩
  · simp

theorem Bundle.search (h : Bundle M L ss) (hm : 0 < M) (hl : Legal M ms)
    (hf : ∀ d ∈ ms, d ∉ L) :
    Census (Solves M k L ms) (Table.search M ms k ss) := by
  induction ms generalizing L ss k with
  | nil =>
    cases k with
    | zero => exact h.done hm _
    | succ k => rw [Table.search]; exact Census.empty
  | cons m ms ih =>
    cases k with
    | zero => exact h.done hm _
    | succ k =>
      rw [Table.search]
      split
      · exact Census.empty
      have hu := h.filter (active M (k+1) (m::ms))
      have hn := hf m (List.mem_cons_self ..)
      have ht : ∀ d ∈ ms, d ∉ L := fun d hd => hf d (List.mem_cons_of_mem _ hd)
      have hf' : ∀ d ∈ ms, d ∉ insert m L := by
        intro d hd he
        rcases mem_insert.mp he with rfl|he
        · exact hl.fresh hd
        · exact ht d hd he
      obtain ⟨hm',hd⟩ := hl.entries m (List.mem_cons_self ..)
      have hk : (insert m L).card+k = L.card+(k+1) := by rw [card_insert_of_notMem hn]; omega
      refine (ih (k := k+1) hu hl.tail ht).join
        (ih (k := k) (hu.extend hm' hd hn) hl.tail hf') ?_ ?_ ?_
      · rintro C ⟨hc,hp,ho,hs,he⟩
        exact ⟨hc,hp,ho,hs,he.trans (union_subset_union (Subset.refl _) (by simp))⟩
      · rintro C ⟨hc,hp,ho,hs,he⟩
        rw [hk] at hc
        refine ⟨hc,hp,ho,(subset_insert _ _).trans hs,he.trans ?_⟩
        simp
      · rintro C D ⟨_,_,_,_,hc⟩ ⟨_,_,_,hd,_⟩ he
        have hx := hc (show m ∈ Table.support C by rw [he]; exact hd (mem_insert_self _ _))
        exact hl.fresh (List.mem_toFinset.mp ((mem_union.mp hx).resolve_left hn))

theorem table_sound (hm : 0 < M) (k : ℕ) :
    Census (fun C => Member k C.toFinset ∧ Primitive k C.toFinset ∧ period C.toFinset = M)
      (table M k) := by
  have hs : Bundle M ∅ [start M] := by
    refine ⟨?_,?_,by simp⟩
    · simpa using start_well hm
    · simp [Node.sys,start]
  refine (hs.search (k := k) hm (mods_legal hm) (by simp)).mono ?_
  rintro C ⟨hc,hp,ho,_⟩
  exact ⟨by simpa using hc,primitive_of_odd ho,hp⟩

end Early.Cover.Table
