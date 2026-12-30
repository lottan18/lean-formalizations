import GroupIntersective.SparseUniform
import GroupIntersective.TheoremA

/-! Lemma 12.1 and the total mass with κ at least two. All moduli are
actual integers. A failure of either bound already provides the
required progression, with the same constants in both cases. -/
noncomputable section
open Real Finset Polynomial Filter
namespace GroupIntersective.Sparse

variable {ε C X D δ ξ b : ℝ} {d j R t : ℕ} {h : ℤ[X]} {hi : IsIntersective h}
  {A : Finset ℤ} {P : Finset (ℕ × ℕ)}

/-- The common density branch for the two applications of (12.6). -/
theorem progression_of_fiber (w : Window h.natDegree ε C (density A X) X)
    (hA : A ⊆ box X) (hD : 11*(h.natDegree:ℝ)+1 ≤ D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hj : 1 ≤ j) (hj' : (j:ℝ) ≤ 2*loss (density A X))
    (hR : 0 < R) (hr : log R ≤ 11*(loss (density A X))^(1+ε)*j)
    (hf : DenseFiber A X R (2^j*density A X)) : SparseGain hi ε D δ X A := by
  let : NeZero R := ⟨hR.ne'⟩
  have hl := Window.scaled_cost hi w hR hr hj
  have hpos : 0 < 2*(scale hi R:ℝ) := by have := scale_pos hi R; positivity
  apply dense_gain hi hA w.hX hδ hδ' hj hj' _ _ hf
  · apply (log_le_log_iff hpos w.hX).mp
    apply hl.trans
    apply le_trans _ w.big
    apply (mul_le_mul_of_nonneg_left hj' (by have := w.hL0; positivity :
      0 ≤ (11*(h.natDegree:ℝ)+1)*(loss (density A X))^(1+ε))).trans
    linarith only [mul_pos w.hB0 w.hL0,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) h.natDegree) (mul_pos w.hB0 w.hL0).le]
  · apply (log_le_iff_le_exp hpos).mp
    exact hl.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD w.hB0.le) (by positivity))

theorem equation_12_5 {v : Fin d → ℕ} (w : Window h.natDegree ε C (density A X) X)
    (hA : A ⊆ box X) (hD : 11*(h.natDegree:ℝ)+1 ≤ D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hd : 1 ≤ d)
    (hs : ∀ z ∈ P, InClass (arcCount (ε/6) C (density A X)) ((loss (density A X))^(1+ε)) t d z)
    (hv : ∀ z ∈ P, bands ((loss (density A X))^(1+ε)) d z.1 = v) (hne : P.Nonempty)
    (hno : ¬ SparseGain hi ε D δ X A) (ξ : ℝ) :
    energy A ξ P ≤ (80*exp 1*d/(loss (density A X))^(1+ε))^d * exp (height v) *
      (4*(density A X)^2*X^2) := by
  obtain ⟨R,U,hU,hR,hr,hdiv,he⟩ := equation_12_8 A ξ w.band_size hd hs hv hne
    (w.log_arc.trans w.hB)
  rcases common_modulus ξ w.hX hR (w.modulus_small hR hr)
    (fun z hz => ⟨(hs z (hU hz)).1,hdiv z hz⟩) with hsmall|hf
  · exact he.trans (mul_le_mul_of_nonneg_left hsmall (by have := w.hL0; positivity))
  · exfalso
    apply hno
    apply progression_of_fiber w hA hD hδ hδ' (j:=1) le_rfl _ hR
    · simpa using hr
    · simpa using hf
    · rw [Nat.cast_one]; linarith [w.hL]

theorem lemma_12_1 {v : Fin d → ℕ}
    (w : Window h.natDegree ε C (density A X) X)
    (hA : A ⊆ box X) (hD : 11*(h.natDegree:ℝ)+1 ≤ D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (ht : t ≠ 0) (hd : 1 ≤ d)
    (hs : ∀ z ∈ P, InClass (arcCount (ε/6) C (density A X)) ((loss (density A X))^(1+ε)) t d z)
    (hv : ∀ z ∈ P, bands ((loss (density A X))^(1+ε)) d z.1 = v) (hne : P.Nonempty)
    (hno : ¬ SparseGain hi ε D δ X A) (ξ : ℝ) :
    weighted ε A ξ P ≤ qDecay 2 (ε/6) t * (4*(density A X)^2*X^2) *
      (rate ε (loss (density A X)))^d * ∏ i : Fin d, (tailRatio ε)^(v i) := by
  obtain ⟨z,hz⟩ := hne
  have ht' : (t:ℝ) ≤ arcCount (ε/6) C (density A X) := by
    rw [← (hs z hz).2.1]
    exact (Nat.cast_le.mpr (star_le (hs z hz).1)).trans (mem_fractions.mp (hs z hz).1).2.1
  have hr := w.first_bound (Nat.pos_of_ne_zero ht) ht'
  have hs' := first_pos ht ((loss (density A X))^(1+ε))
  have hRX := w.modulus_small hs' (by linarith [w.hB0])
  have hm : 0 < 4*(density A X)^2*X^2 := by have := w.ha; have := w.hX; positivity
  apply equation_12_9 w.he w.hL w.band_size hd hm hs hv _
    (equation_12_5 w hA hD hδ hδ' hd hs hv ⟨z,hz⟩ hno ξ)
  rcases equation_12_4 theorem_A hs ξ hA ht w.hX hRX w.ha (by linarith [w.ha'])
    hd (w.degree_le (hs z hz)) (w.level_size hs' hr) with hsmall|hf
  · apply hsmall.trans
    norm_num
    have := w.hL0
    gcongr
    norm_num
  · obtain ⟨S,hS,hj,hj',hdense⟩ := hf
    exact False.elim (hno (progression_of_fiber w hA hD hδ hδ' hj hj'
      (Nat.mul_pos hs' (family_modulus_pos hS))
      (w.selected_bound (Nat.pos_of_ne_zero ht) ht' hS hj) hdense))

theorem high_mass (he : 0 < ε) (he' : ε < 6) (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ (h : ℤ[X]) (hi : IsIntersective h)
      (C X D δ ξ : ℝ) (A : Finset ℤ), L = loss (density A X) →
      Window h.natDegree ε C (density A X) X → A ⊆ box X →
      11*(h.natDegree:ℝ)+1 ≤ D → 0 < δ → δ ≤ 1 → ¬ SparseGain hi ε D δ X A →
      weighted ε A ξ (high (arcCount (ε/6) C (density A X)) (L^(1+ε))) ≤
        b/2 * (density A X)^2*X^2 := by
  filter_upwards [sum_high he he' hb] with L hL
  intro h hi C X D δ ξ A heq w hA hD hδ hδ' hno
  subst L
  rw [show b/2*(density A X)^2*X^2 = b/8*(4*(density A X)^2*X^2) by ring]
  apply hL A ξ _ _ _ (by positivity)
  intro t d ht hd P _ _ hs
  apply sum_classes he w.hL0 (by positivity)
  intro s hsub hne v hv
  exact lemma_12_1 w hA hD hδ hδ' ht hd (fun z hz => hs z (hsub hz)) hv hne hno ξ

end GroupIntersective.Sparse
