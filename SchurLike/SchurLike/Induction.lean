import SchurLike.Expand

/-! Proposition 4 with strictness for at least two vertices. To account
for equality at d=1, use Lemma 2 to exclude a monochromatic triangle
and apply the induction hypothesis to the remaining neighborhood. -/
noncomputable section
open Finset
open scoped Classical
namespace SchurLike
variable {r m N : ℕ} (φ : ℕ → Fin r) {H : Finset ℕ} {x y v : ℕ} {c : Fin r}

theorem triangle (hH : H ⊆ Icc 1 (N+1)) (hm : 1 ≤ m)
    (hfree : ¬Solution φ N m) (hv : v ∈ H) (hx : x ∈ H) (hy : y ∈ H)
    (he : edge φ c v x) (hf : edge φ c v y) : ¬edge φ c x y := by
  have hstep (u z : ℕ) (hz : z ∈ H) (hu : u < z) (he : edge φ c u z) :
      z ∈ Z φ H u c 1 0 := by
    have he' : step φ c u z := he.resolve_right (fun h => hu.not_ge h.1.le)
    rw [Z]
    exact mem_filter.mpr ⟨hz,Or.inl ⟨u,by simp,he'⟩⟩
  intro hg
  have hvx := edge_ne φ he
  have hvy := edge_ne φ hf
  have hxy := edge_ne φ hg
  rcases (show (v<x ∧ v<y) ∨ (x<v ∧ x<y) ∨ (y<v ∧ y<x) by omega) with h|h|h
  · exact lemma_2 φ hH hv hfree hm _ (hstep _ _ hx h.1 he) _ (hstep _ _ hy h.2 hf) hg
  · exact lemma_2 φ hH hx hfree hm _ (hstep _ _ hv h.1 (edge_symm φ he)) _
      (hstep _ _ hy h.2 hg) hf
  · exact lemma_2 φ hH hy hfree hm _ (hstep _ _ hv h.1 (edge_symm φ hf)) _
      (hstep _ _ hx h.2 (edge_symm φ hg)) he

theorem degree_one (hH : H ⊆ Icc 1 (N+1)) (hm : 1 ≤ m)
    (hfree : ¬Solution φ N m) (hv : v ∈ H) (hd : degree φ H v = 1)
    (ih : mass φ m (H.erase v) (H.erase v) ≤ 1) : mass φ m H H < 1 := by
  obtain ⟨c,hc⟩ := card_eq_one.mp hd
  let K := H.erase v
  have hs : K ⊆ H := erase_subset _ _
  have he (x : ℕ) (hx : x ∈ K) : edge φ c v x := by
    obtain ⟨a,ha⟩ := edge_exists φ (mem_erase.mp hx).1.symm
    have h : a ∈ colors φ H v := (mem_colors φ).mpr ⟨x,hs hx,ha⟩
    rw [hc,mem_singleton] at h
    exact h ▸ ha
  have hind : Independent φ c K :=
    fun x hx y hy => triangle φ hH hm hfree hv (hs hx) (hs hy) (he x hx) (he y hy)
  have ha (x : ℕ) (hx : x ∈ K) : c ∈ colors φ H x :=
    (mem_colors φ).mpr ⟨v,hv,edge_symm φ (he x hx)⟩
  have h := (mass_gain φ m hs hind ha
    (d:=1) (fun x hx => card_pos.mpr ⟨c,ha x hx⟩)).trans ih
  rw [factor,radical_one] at h
  have hw : weight φ m H v = 1/3 := by rw [weight,hd,weightAt,bound_one,one_div]
  have hh : mass φ m H H = weight φ m H v + mass φ m H K := (add_sum_erase H _ hv).symm
  linarith

theorem weighted_induction (hm : 1 ≤ m) (hfree : ¬Solution φ N m)
    (H : Finset ℕ) (hH : H ⊆ Icc 1 (N+1)) :
    mass φ m H H ≤ 1 ∧ (1 < H.card → mass φ m H H < 1) := by
  induction H using Finset.strongInductionOn
  · rename_i H ih
    by_cases hcard : 1 < H.card
    case neg =>
      refine ⟨?_,fun h => (hcard h).elim⟩
      calc
        _ ≤ ∑ _ ∈ H, (1:ℝ) := by
          apply sum_le_sum
          intro x _
          exact (weightAt_anti m (Nat.zero_le (degree φ H x))).trans_eq (by simp [weightAt])
        _ ≤ _ := by simpa using (show (H.card:ℝ) ≤ 1 by exact_mod_cast le_of_not_gt hcard)
    have hrec (K : Finset ℕ) (hK : K ⊆ H) (hlt : K.card < H.card) :=
      ih K (show K ⊂ H from ⟨hK,fun h => hlt.not_ge (card_le_card h)⟩) (hK.trans hH)
    have hrec' (K : Finset ℕ) (hK : K ⊆ H) (hlt : K.card < H.card) := (hrec K hK hlt).1
    suffices h : mass φ m H H < 1 from ⟨h.le,fun _ => h⟩
    obtain ⟨v,hv,hmin⟩ := exists_min_image H (degree φ H) (card_pos.mp (by omega))
    have hd := degree_pos φ hcard v
    rcases (show degree φ H v = 1 ∨ 1 < degree φ H v by omega) with h1|hd'
    · exact degree_one φ hH hm hfree hv h1 (hrec' _ (erase_subset _ _) (card_erase_lt_of_mem hv))
    obtain ⟨c,_,hfirst⟩ := first_choice φ m hcard hv
    by_cases hexp : Expands φ m (degree φ H v) H v c
    · exact expanding_case φ hH hm hfree hv hd' hmin hfirst hexp hrec'
    unfold Expands at hexp
    push Not at hexp
    obtain ⟨i,j,hi,him,hj,hne,hsmall⟩ := hexp
    let S := Z φ H v c i j
    have hsub : S ⊆ H := Z_subset φ hv _ _
    have hinc (x : ℕ) (hx : x ∈ S) : c ∈ colors φ H x :=
      (mem_colors φ).mpr (Z_incident φ hv hi hx)
    obtain ⟨K,hK,hlt,hle,hK'⟩ := deletion φ hsub hne (lemma_2 φ hH hv hfree him)
      hinc (fun x hx => hmin _ (hsub hx)) hsmall
    exact hle.trans_lt ((hrec K hK hlt).2 (hK' hd'))

theorem proposition_4 (hm : 1 ≤ m) (hfree : ¬Solution φ N m)
    (H : Finset ℕ) (hH : H ⊆ Icc 1 (N+1)) : mass φ m H H ≤ 1 :=
  (weighted_induction φ hm hfree H hH).1

end SchurLike
