import SchurLike.Choice

/-! Case 1 of Proposition 4. Delete the color neighborhood and use the
weight gain inside the surviving independent set. -/
noncomputable section
open Finset
open scoped Classical
namespace SchurLike
variable {r m d : ℕ} (φ : ℕ → Fin r) {H S : Finset ℕ} {c : Fin r}

theorem deletion (hS : S ⊆ H) (hne : S.Nonempty) (hind : Independent φ c S)
    (hc : ∀ x ∈ S, c ∈ colors φ H x) (hd : ∀ x ∈ S, d ≤ degree φ H x)
    (hsmall : mass φ m H (neighbors φ H c S) ≤ 2*radical m d * mass φ m H S) :
    ∃ K : Finset ℕ, K ⊆ H ∧ K.card < H.card ∧ mass φ m H H ≤ mass φ m K K ∧
      (1 < d → 1 < K.card) := by
  let B := neighbors φ H c S
  let K := H \ B
  have hb : B ⊆ H := filter_subset _ _
  have hk : K ⊆ H := sdiff_subset
  have hs : S ⊆ K := by
    intro x hx
    apply mem_sdiff.mpr
    refine ⟨hS hx,?_⟩
    intro hy
    obtain ⟨_,y,hy,he⟩ := mem_filter.mp hy
    exact hind y hy x hx he
  have hlost (x : ℕ) (hx : x ∈ S) : c ∉ colors φ K x := by
    intro h
    obtain ⟨y,hy,he⟩ := (mem_colors φ).mp h
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hk hy,x,hx,he⟩)
  have hlt : K.card < H.card := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,he⟩ := (mem_colors φ).mp (hc x hx)
    exact card_lt_card ⟨hk,fun h => hlost x hx ((mem_colors φ).mpr ⟨y,h hy,he⟩)⟩
  refine ⟨K,hk,hlt,?_,?_⟩
  · have hgain : factor m d * mass φ m H S ≤ mass φ m K S := by
      rw [mass,mass,mul_sum]
      exact sum_le_sum fun x hx => color_gain φ m hk (hc x hx) (hlost x hx) (hd x hx)
    have hrest : mass φ m H (K \ S) ≤ mass φ m K (K \ S) :=
      sum_le_sum fun x _ => weight_mono φ hk m x
    have h1 : mass φ m H H = mass φ m H K + mass φ m H B :=
      (sum_sdiff hb).symm
    have h2 (J : Finset ℕ) : mass φ m J K = mass φ m J (K \ S) + mass φ m J S :=
      (sum_sdiff hs).symm
    change mass φ m H B ≤ _ at hsmall
    rw [factor] at hgain
    linarith only [hsmall,hgain,hrest,h1,h2 H,h2 K]
  · intro hd'
    obtain ⟨x,hx⟩ := hne
    by_cases hx' : 1 < S.card
    · exact hx'.trans_le (card_le_card hs)
    have hsubset : colors φ H x ⊆ insert c (colors φ K x) := by
      intro a ha
      by_cases he : a = c
      · exact mem_insert.mpr (Or.inl he)
      obtain ⟨y,hy,hxy⟩ := (mem_colors φ).mp ha
      apply mem_insert.mpr
      right
      apply (mem_colors φ).mpr
      refine ⟨y,mem_sdiff.mpr ⟨hy,?_⟩,hxy⟩
      intro hy'
      obtain ⟨_,z,hz,hzy⟩ := mem_filter.mp hy'
      have hz' := card_le_one.mp (le_of_not_gt hx') z hz x hx
      subst z
      rcases hxy with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hzy with ⟨h3,h4⟩|⟨h3,h4⟩
      all_goals first | exact he (h2.symm.trans h4) | omega
    have hdeg := card_le_card hsubset
    have hcnt := card_insert_le c (colors φ K x)
    have hn : 1 < (colors φ H x).card := hd'.trans_le (hd x hx)
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (colors φ K x).card by omega)
    obtain ⟨y,hy,hxy⟩ := (mem_colors φ).mp ha
    exact one_lt_card.mpr ⟨x,hs hx,y,hy,edge_ne φ hxy⟩

end SchurLike
