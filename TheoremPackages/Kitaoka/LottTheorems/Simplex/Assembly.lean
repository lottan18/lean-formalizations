import LottTheorems.Simplex.FullBox
import LottTheorems.Simplex.ScaleConclusion
import LottTheorems.Simplex.MixedNorms

/-! Combine the full-box count at R=floor(N/B) with the §9 arc bounds.
Both remaining analytic and arithmetic inputs refer to the paper's actual objects. -/
namespace LottTheorems.Simplex
open Filter Topology
set_option maxHeartbeats 1500000

/-- Applying the full minor-arc norm estimate to the actual telescoping inputs gives
the density factor in §9. Here L is the number of edges. -/
theorem minorArc_for_balancedInputs {K d N R : ℕ} (Δ : Fin K → Point d)
    (hN : 0 < N) (hKd : 2*K.choose 2 ≤ K*d)
    {Q C γ α : ℝ} (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hα : 0 < α) (hα₁ : α ≤ 1)
    {A : Finset (Point d)} (hA : A ⊆ box d N) (hcard : (A.card:ℝ) = α*(N:ℝ)^d)
    (hminor : ∀ F : Fin K → Point d → ℝ,
      ‖arcContribution Δ N R F (torusMajorArcs Q R)ᶜ‖ ≤
        C * Q^(-(γ/(K.choose 2:ℝ))) * (N:ℝ)^((K:ℝ)*d/2-2*(K.choose 2)) *
          ∏ i, Real.sqrt (∑ x ∈ box d N, F i x ^ 2)) (j : ℕ) :
    ‖arcContribution Δ N R (balancedInputs (fun _ ↦ indicatorWeight A) (fun _ _ ↦ α) j)
        (torusMajorArcs Q R)ᶜ‖ ≤ C * (Q^(-(γ/(K.choose 2:ℝ))) * α^(-((K:ℝ)/2))) *
          (α^K*(N:ℝ)^(countExponent K d)) := by
  let F : Fin K → Point d → ℝ := balancedInputs (fun _ ↦ indicatorWeight A) (fun _ _ ↦ α) j
  let H := C * Q^(-(γ/(K.choose 2:ℝ)))
  have hH : 0 ≤ H := mul_nonneg hC (Real.rpow_nonneg hQ _)
  have he : α^(-((K:ℝ)/2)) * α^K = α^((K:ℝ)/2) := by
    rw [← Real.rpow_natCast α K, ← Real.rpow_add hα]
    congr 1
    ring
  calc
    _ ≤ H * (N:ℝ)^((K:ℝ)*d/2-2*(K.choose 2)) * Real.sqrt (α*(N:ℝ)^d)^K :=
      (hminor F).trans (mul_le_mul_of_nonneg_left (mixed_input_l2_product hA hα.le hα₁ hcard j)
        (mul_nonneg hH (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    _ = H * (α^((K:ℝ)/2) * (N:ℝ)^(countExponent K d)) := by
      rw [mul_assoc,minor_mixed_exponents hN hα hKd,countExponent]
    _ = _ := by rw [← he]; dsimp [H]; ring

/-- The uniform major and minor estimates at R=floor(N/B), in precisely the
eventual form delivered by the cutoff argument in §9. -/
def MixedArcBounds {K d : ℕ} (Δ : Fin K → Point d) (B : ℕ) : Prop :=
  ∃ C κ γ : ℝ, 0 ≤ C ∧ 0 < κ ∧ 0 < γ ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in 𝓝[>] 0, ∃ Nc : ℕ, ∀ N₀ : ℕ, Nc ≤ N₀ →
    ∀ N > N₀, ∀ A : Finset (Point d), A ⊆ box d N → ¬HasSimilarCopy Δ A →
      let α := (A.card:ℝ)/(N:ℝ)^d
      let Q := (N:ℝ)^κ
      let Z := α^K*(N:ℝ)^(countExponent K d)
      (N₀:ℝ)^c < α*(N:ℝ)^c → SmallerScaleBound Δ ((N₀:ℝ)^c) c N → ∀ j < K,
        let F : Fin K → Point d → ℝ := balancedInputs (fun _ ↦ indicatorWeight A) (fun _ _ ↦ α) j
        ‖arcContribution Δ N (N/B) F (torusMajorArcs Q (↑(N/B : ℕ) : ℝ))‖ ≤ ε * Z ∧
        ‖arcContribution Δ N (N/B) F (torusMajorArcs Q (↑(N/B : ℕ) : ℝ))ᶜ‖ ≤
          C*(Q^(-(γ/(K.choose 2:ℝ))) * α^(-((K:ℝ)/2)))*Z

/-- The global arbitrary-input estimate of Proposition 7.1 and the major-arc
estimate (9.8) supply the mixed bounds. The threshold for the former can be
fixed before choosing c. The power of N in Proposition 7.1 uses R comparable
with N for the fixed integer B. -/
theorem mixedArcBounds_of_global_minor {K d B : ℕ} (Δ : Fin K → Point d)
    (hKd : 2*K.choose 2 ≤ K*d) {C κ γ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) (hγ : 0 < γ)
    (hminor : ∃ Nm : ℕ, ∀ N > Nm, ∀ F : Fin K → Point d → ℝ,
      ‖arcContribution Δ N (N/B) F (torusMajorArcs ((N:ℝ)^κ) (↑(N/B : ℕ) : ℝ))ᶜ‖ ≤
        C * ((N:ℝ)^κ)^(-(γ/(K.choose 2:ℝ))) * (N:ℝ)^((K:ℝ)*d/2-2*(K.choose 2)) *
          ∏ i, Real.sqrt (∑ x ∈ box d N, F i x ^ 2))
    (hmajor : ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in 𝓝[>] 0, ∃ Nc : ℕ, ∀ N₀ : ℕ, Nc ≤ N₀ →
      ∀ N > N₀, ∀ A : Finset (Point d), A ⊆ box d N → ¬HasSimilarCopy Δ A →
        let α := (A.card:ℝ)/(N:ℝ)^d
        (N₀:ℝ)^c < α*(N:ℝ)^c → SmallerScaleBound Δ ((N₀:ℝ)^c) c N → ∀ j < K,
          let F : Fin K → Point d → ℝ := balancedInputs (fun _ ↦ indicatorWeight A) (fun _ _ ↦ α) j
          ‖arcContribution Δ N (N/B) F (torusMajorArcs ((N:ℝ)^κ) (↑(N/B : ℕ) : ℝ))‖ ≤
            ε*(α^K*(N:ℝ)^(countExponent K d))) : MixedArcBounds Δ B := by
  obtain ⟨Nm,hm⟩ := hminor
  refine ⟨C,κ,γ,hC,hκ,hγ,?_⟩
  intro ε hε
  filter_upwards [hmajor ε hε] with c hc
  obtain ⟨Nc,hmj⟩ := hc
  refine ⟨max Nm Nc,?_⟩
  intro N₀ hN₀ N hN A hA hfree
  dsimp only
  intro hbad hind j hj
  have hn : 0 < N := by omega
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr hn
  let α := (A.card:ℝ)/(N:ℝ)^d
  have hα : 0 < α := by
    apply pos_of_mul_pos_left (b := (N:ℝ)^c) _ (Real.rpow_nonneg hn'.le _)
    exact lt_of_le_of_lt (Real.rpow_nonneg (Nat.cast_nonneg _) _) hbad
  have hcount : (A.card:ℝ) ≤ (N:ℝ)^d := by
    exact_mod_cast (Finset.card_le_card hA).trans_eq (card_box d N)
  have hα₁ : α ≤ 1 := (div_le_one (pow_pos hn' d)).mpr hcount
  have hcard : (A.card:ℝ) = α*(N:ℝ)^d := by
    dsimp [α]
    field_simp
  refine ⟨hmj N₀ ((le_max_right _ _).trans hN₀) N hN A hA hfree hbad hind j hj,?_⟩
  exact minorArc_for_balancedInputs Δ hn hKd (Real.rpow_nonneg hn'.le _) hC hα hα₁ hA hcard
    (hm N (lt_of_le_of_lt ((le_max_left _ _).trans hN₀) hN)) j

/-- Theorem 1.1 from Lemma 5.1's arithmetic input and the estimates for the K
mixed arc integrals in §9. In particular no density estimate is assumed. -/
theorem powerSaving_of_kitaoka_and_arcs {k d : ℕ} (Δ : Fin (k+1) → Point d)
    (hK : 3 ≤ k+1) (hd : 4*(k+1)+4 ≤ d) (hrep : KitaokaLowerBound Δ)
    (harcs : ∃ Bmin : ℕ, ∀ B ≥ Bmin, 1 < B → MixedArcBounds Δ B) : PowerSaving Δ := by
  obtain ⟨Bmin,hlarge⟩ := harcs
  obtain ⟨B,Nb,hB,hBmin,b,hb,hmodel⟩ := fullBoxPower_of_kitaoka Δ (by omega) hrep Bmin
  obtain ⟨C,κ,γ,hC,hκ,hγ,he⟩ := hlarge B hBmin hB
  exact powerSaving_of_eventually_small_arcs (Nb := Nb) Δ hK hb hC hκ hγ (fun N => N/B) hmodel he

end LottTheorems.Simplex
