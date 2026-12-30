import Early.CoverSound
import Early.CoverExactPeriods

/-! Passage from per-period searches to a list with exactly one
representative of each primitive equivalence class. The total number
of supports is expressed as a finite-set cardinality. -/
open Finset
namespace Early.Cover.Table

def combine (k : ℕ) (ms : List ℕ) := ms.flatMap (fun M => table M k)

def Classifies (k ns nc : ℕ) : Prop :=
  ∃ L : List Code, L.Nodup ∧ L.length = nc ∧ (L.map support).toFinset.card = ns ∧
    (∀ C ∈ L, Member k C.toFinset ∧ Primitive k C.toFinset) ∧
    ∀ S, Member k S → Primitive k S → ∃! C, C ∈ L ∧ Equivalent S C.toFinset

variable {gs : List (List Code)} {R : Code → Prop} {ms : List ℕ} {M k ns nc : ℕ}
  {C D : Code}

theorem Census.no_repeats (h : Census R gs) :
    gs.flatten.Pairwise (fun C D => ¬ Equivalent C.toFinset D.toFinset) := by
  apply List.pairwise_flatten.mpr
  exact ⟨h.inequivalent,h.distinct.imp fun hg C hc D hd he => hg C hc D hd he.support⟩

theorem Census.keys (h : Census R gs) :
    (gs.flatten.map support).toFinset.card = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp h.distinct
    have hs : Census R gs := ⟨fun _ hh => h.nonempty _ (List.mem_cons_of_mem _ hh),
      fun _ hh => h.correct _ (List.mem_cons_of_mem _ hh),
      fun _ hh => h.constant _ (List.mem_cons_of_mem _ hh),
      fun _ hh => h.inequivalent _ (List.mem_cons_of_mem _ hh),ht⟩
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil g (h.nonempty _ (List.mem_cons_self ..))
    have he : (g.map support).toFinset = {support c} := by
      ext x
      rw [List.mem_toFinset,List.mem_map,mem_singleton]
      constructor
      · rintro ⟨d,hd,rfl⟩
        exact h.constant _ (List.mem_cons_self ..) d hd c hc
      · rintro rfl
        exact ⟨c,hc,rfl⟩
    have hn : support c ∉ (gs.flatten.map support).toFinset := by
      intro hh
      obtain ⟨d,hg,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
      obtain ⟨j,hj,hg⟩ := List.mem_flatten.mp hg
      exact hd j hj c hc d hg he.symm
    rw [List.flatten_cons,List.map_append,List.toFinset_append,he,singleton_union,
      card_insert_of_notMem hn,ih hs,List.length_cons]

theorem support_period (he : support C = support D) : period C.toFinset = period D.toFinset := by
  have h (E : Code) : period E.toFinset = (support E).lcm id := by
    rw [support,lcm_image]; rfl
  rw [h C,he,←h D]

theorem combine_sound (k : ℕ) (hn : ms.Nodup) (hp : ∀ M ∈ ms, 0 < M) :
    Census (fun C => Member k C.toFinset ∧ Primitive k C.toFinset ∧ period C.toFinset ∈ ms)
      (combine k ms) := by
  induction ms with
  | nil => exact Census.empty
  | cons m ms ih =>
    obtain ⟨hm,hn⟩ := List.nodup_cons.mp hn
    refine (table_sound (hp _ (List.mem_cons_self ..)) k).join
      (ih hn (fun M hM => hp _ (List.mem_cons_of_mem _ hM))) ?_ ?_ ?_
    · rintro C ⟨hc,ho,he⟩
      exact ⟨hc,ho,List.mem_cons.mpr (Or.inl he)⟩
    · rintro C ⟨hc,ho,he⟩
      exact ⟨hc,ho,List.mem_cons_of_mem _ he⟩
    · rintro C D ⟨_,_,hc⟩ ⟨_,_,hd⟩ he
      exact hm (by rw [←hc,support_period he]; exact hd)

theorem classify (hl : 5 ≤ k) (hk : k ≤ 10)
    (hcount : count (combine k (candidates k)) = (ns,nc)) : Classifies k ns nc := by
  have hs : (candidates k).Nodup ∧ ∀ n ∈ candidates k, 0 < n := by
    interval_cases k <;> decide +kernel
  let gs := combine k (candidates k)
  have hc := combine_sound k hs.1 hs.2
  have ht (C : Code) (h : C ∈ gs.flatten) : Member k C.toFinset ∧ Primitive k C.toFinset := by
    obtain ⟨g,hg,h'⟩ := List.mem_flatten.mp h
    have hh := hc.correct g hg C h'
    exact ⟨hh.1,hh.2.1⟩
  have hv (C : Code) (h : C ∈ gs.flatten) : Valid C.toFinset := (ht C h).1.1
  refine ⟨gs.flatten,?_,congrArg Prod.snd hcount,hc.keys.trans (congrArg Prod.fst hcount),ht,?_⟩
  · exact hc.no_repeats.imp_of_mem fun hc _ hn he => hn (he ▸ Equivalent.refl (hv _ hc))
  intro S hS hp
  obtain ⟨C,hC,he⟩ := table_complete hS rfl ((primitive_iff_odd hS hk).mp hp)
  obtain ⟨g,hg,hC⟩ := List.mem_flatten.mp hC
  have hh : C ∈ gs.flatten := List.mem_flatten.mpr
    ⟨g,List.mem_flatMap_of_mem (period_candidate hS hk hp) hg,hC⟩
  refine ⟨C,⟨hh,he⟩,?_⟩
  rintro D ⟨hd,hd'⟩
  have hu : ∀ ⦃X⦄, X ∈ gs.flatten → ∀ ⦃Y⦄, Y ∈ gs.flatten →
      Equivalent X.toFinset Y.toFinset → X = Y :=
    List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl)
      (hc.no_repeats.imp fun hn h => (hn h).elim)
      (hc.no_repeats.imp_of_mem fun _ hy hn h => (hn (Equivalent.symm (hv _ hy) h)).elim)
  exact hu hd hh (Equivalent.trans (hv D hd) (Equivalent.symm hS.1 hd') he)

end Early.Cover.Table
