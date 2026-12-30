import Early.RamseyAccount

/-! The two values depend only on the multiset of positive coordinates.
This simultaneously handles a permutation and the deletion of any number
of zero coordinates. -/
noncomputable section
open Finset
namespace Early.Ramsey
variable {r s : ℕ}

lemma compare_accounts (x : State r) (y : State s) (f : Fin s ↪ Fin r)
    (h : ∀ i, x (f i) = y i) (h' : ∀ i ∉ Set.range f, x i = 0) :
    mainTerm x = mainTerm y ∧ waste x = waste y := by
  have hm : active x = (active y).map f := by
    ext i
    by_cases hi : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hi
      simp [h]
    rw [mem_active,h' i hi,mem_map]
    simp only [lt_self_iff_false,false_iff]
    exact fun ⟨j,_,he⟩ => hi ⟨j,he⟩
  have hc : (active x).card = (active y).card := by rw [hm,card_map]
  have hs : size x = size y := by
    rw [← sum_active,← sum_active y,hm,sum_map]
    simp only [h]
  rcases le_or_gt (active y).card 1 with hu | hu
  · have hu' := hc.le.trans hu
    rw [main_small hu,main_small hu',waste_small hu,waste_small hu',hs]
    exact ⟨rfl,rfl⟩
  have ht : 2 ≤ (active x).card := by omega
  have ih (i : Fin s) (hi : i ∈ active y) :
      mainTerm (down x (f i)) = mainTerm (down y i) ∧
      waste (down x (f i)) = waste (down y i) := by
    have _hf : f i ∈ active x := mem_active.mpr (by rw [h]; exact mem_active.mp hi)
    refine compare_accounts _ _ f ?_ ?_
    · intro j
      simp only [down,EmbeddingLike.apply_eq_iff_eq,h]
    intro j hj
    rw [down_ne (show j ≠ f i from fun he => hj ⟨i,he.symm⟩)]
    exact h' j hj
  rw [main_step hu,main_step ht,waste_step hu,waste_step ht,hc,hm,sum_map,sum_map]
  rw [sum_congr rfl (fun i hi => (ih i hi).1),sum_congr rfl (fun i hi => (ih i hi).2)]
  exact ⟨rfl,rfl⟩
termination_by size x
decreasing_by exact size_down_lt _hf

theorem permute_accounts (x : State r) (e : Equiv.Perm (Fin r)) :
    mainTerm x = mainTerm (x ∘ e) ∧ waste x = waste (x ∘ e) :=
  compare_accounts _ _ e.toEmbedding (fun _ => rfl)
    (fun i hi => (hi (e.surjective i)).elim)

theorem remove_zeros (x : State r) (n : ℕ) (h : (active x).card = n) :
    ∃ y : State n, (∀ i, 0 < y i) ∧ mainTerm x = mainTerm y ∧ waste x = waste y := by
  let e := (equivFinOfCardEq h).symm
  let f : Fin n ↪ Fin r := ⟨fun i => (e i).val,
    fun _ _ hi => e.injective (Subtype.ext hi)⟩
  refine ⟨x ∘ f,fun i => (mem_active (x:=x) (i:=(e i).val)).mp (e i).property,compare_accounts _ _ f
    (fun _ => rfl) ?_⟩
  intro i hi
  by_contra! hp
  obtain ⟨a,ha⟩ := e.surjective ⟨i,mem_active.mpr (Nat.pos_of_ne_zero hp)⟩
  exact hi ⟨a,congrArg Subtype.val ha⟩

end Early.Ramsey
