import SchurLike.Weights

/-! The two pigeonhole choices in Proposition 4. -/
noncomputable section
open Finset
open scoped Classical
namespace SchurLike
variable {r m d : ℕ} (φ : ℕ → Fin r) {H S : Finset ℕ} {x y v : ℕ} {c : Fin r}

theorem edge_exists (h : x ≠ y) : ∃ c, edge φ c x y := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨φ (y-x),Or.inl ⟨h,rfl⟩⟩
  exact ⟨φ (x-y),Or.inr ⟨h,rfl⟩⟩

theorem degree_pos (h : 1 < H.card) (x : ℕ) : 0 < degree φ H x := by
  obtain ⟨y,hy,hne⟩ := exists_mem_ne h x
  obtain ⟨c,hc⟩ := edge_exists φ hne.symm
  exact card_pos.mpr ⟨c,(mem_colors φ).mpr ⟨y,hy,hc⟩⟩

theorem first_choice (m : ℕ) (h : 1 < H.card) (hv : v ∈ H) :
    ∃ c ∈ colors φ H v,
      mass φ m H H - weight φ m H v ≤ degree φ H v * mass φ m H (neighbors φ H c {v}) := by
  let C := colors φ H v
  let W := weight φ m H
  let B := fun c => mass φ m H (neighbors φ H c {v})
  have hC : C.Nonempty := card_pos.mp (degree_pos φ h v)
  have hsum : (∑ y ∈ H.erase v, W y) ≤ ∑ c ∈ C, B c := by
    have he (c : Fin r) : B c = ∑ y ∈ H, if edge φ c v y then W y else 0 := by
      simp [B,mass,neighbors,W,sum_filter]
    simp_rw [he]
    rw [sum_comm]
    apply le_trans (b:=∑ y ∈ H.erase v, ∑ c ∈ C, if edge φ c v y then W y else 0)
    · apply sum_le_sum
      intro y hy
      obtain ⟨hneq,hy⟩ := mem_erase.mp hy
      obtain ⟨c,hc⟩ := edge_exists φ hneq.symm
      have hm : c ∈ C := (mem_colors φ).mpr ⟨y,hy,hc⟩
      apply le_trans _ (single_le_sum (f:=fun i => if edge φ i v y then W y else 0) _ hm)
      · rw [if_pos hc]
      · intro i _
        split <;> first | exact le_rfl | exact (weight_pos φ _ _ _).le
    · apply sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      intro y _ _
      apply sum_nonneg
      intro i _
      split <;> first | exact le_rfl | exact (weight_pos φ _ _ _).le
  obtain ⟨c,hc,hm⟩ := exists_max_image C B hC
  refine ⟨c,hc,?_⟩
  have hh := hsum.trans (sum_le_sum (fun a ha => hm a ha))
  rw [sum_const,nsmul_eq_mul] at hh
  change (∑ y ∈ H, W y) - W v ≤ (C.card:ℝ) * B c
  rw [← add_sum_erase H W hv,add_sub_cancel_left]
  exact hh

theorem next_choice (m : ℕ) (H : Finset ℕ) (v : ℕ) (c : Fin r) (i j : ℕ) :
    ∃ k : ℕ, (k=j ∨ k=j+1) ∧
      mass φ m H (neighbors φ H c (Z φ H v c i j)) ≤ 2*mass φ m H (Z φ H v c (i+1) k) := by
  let U := Z φ H v c (i+1) j
  let V := Z φ H v c (i+1) (j+1)
  have he : mass φ m H (U ∪ V) ≤ mass φ m H U + mass φ m H V := by
    have h : 0 ≤ mass φ m H (U ∩ V) := sum_nonneg fun _ _ => (weight_pos φ _ _ _).le
    exact (le_add_of_nonneg_right h).trans_eq sum_union_inter
  have h := (mass_mono φ m H (lemma_3 φ H v c i j)).trans he
  rcases le_total (mass φ m H U) (mass φ m H V) with hu|hv
  · exact ⟨j+1,Or.inr rfl,h.trans (by change _ ≤ 2*mass φ m H V; linarith)⟩
  exact ⟨j,Or.inl rfl,h.trans (by change _ ≤ 2*mass φ m H U; linarith)⟩

theorem neighbor_proper (hS : S ⊆ H) (hc : ∀ x ∈ S, c ∈ colors φ H x)
    (hind : Independent φ c S) (hne : S.Nonempty) : S.card < H.card := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,he⟩ := (mem_colors φ).mp (hc x hx)
  exact card_lt_card ⟨hS,fun h => hind x hx y (h hy) he⟩

end SchurLike
