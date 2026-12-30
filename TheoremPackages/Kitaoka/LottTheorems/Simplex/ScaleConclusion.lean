import LottTheorems.Simplex.ScaleArcs
import LottTheorems.Simplex.ScaleInduction

/-! # Uniform choices of the Section 9 parameters
The inputs are the full-box lower bound, the weighted major-arc estimate (9.8),
and the minor-arc bound from Proposition 7.1 for the K actual mixed inputs.
All local density and scale quantifiers are those of the induction in v4.
-/
namespace LottTheorems.Simplex
noncomputable section
open Filter Topology

/-- The final induction on scale from the analytic estimates for the actual major and
minor arc integrals. The choice of c precedes the choice of N₀. -/
theorem powerSaving_of_eventually_small_arcs {K d Nb : ℕ} (Δ : Fin K → Point d) (hK : 3 ≤ K)
    {b C κ γ : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hκ : 0 < κ) (hγ : 0 < γ)
    (R : ℕ → ℕ)
    (hmodel : ∀ N > Nb, 0 < R N ∧
      b*(N:ℝ)^(countExponent K d) ≤ weightedCount Δ N (R N) (fun _ _ ↦ 1))
    (harcs : ∀ ε : ℝ, 0 < ε → ∀ᶠ c : ℝ in 𝓝[>] 0, ∃ Nc : ℕ, ∀ N₀ : ℕ, Nc ≤ N₀ →
      ∀ N > N₀, ∀ A : Finset (Point d), A ⊆ box d N → ¬HasSimilarCopy Δ A →
        let α := (A.card:ℝ)/(N:ℝ)^d
        let Q := (N:ℝ)^κ
        let Z := α^K*(N:ℝ)^(countExponent K d)
        (N₀:ℝ)^c < α*(N:ℝ)^c → SmallerScaleBound Δ ((N₀:ℝ)^c) c N → ∀ j < K,
          let F : Fin K → Point d → ℝ := balancedInputs (fun _ ↦ indicatorWeight A) (fun _ _ ↦ α) j
          ‖arcContribution Δ N (R N) F (torusMajorArcs Q (R N))‖ ≤ ε * Z ∧
          ‖arcContribution Δ N (R N) F (torusMajorArcs Q (R N))ᶜ‖ ≤
            C*(Q^(-(γ/(K.choose 2:ℝ))) * α^(-((K:ℝ)/2)))*Z) : PowerSaving Δ := by
  let L := (K.choose 2:ℝ)
  have hL : 0 < L := by dsimp [L]; exact_mod_cast (Nat.choose_pos (show 2 ≤ K by omega))
  have hK' : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  let B := b/(4*(K:ℝ))
  have hB : 0 < B := by dsimp [B]; positivity
  have hcut : 0 < 2*(κ*γ/L)/K := by positivity
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hcp : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  obtain ⟨c, ⟨hc,hcm⟩, Nc, ha⟩ :=
    ((hcp.and ((tendsto_order.mp hid).2 _ hcut)).and (harcs B hB)).exists
  have hce : c*(K:ℝ)/2 < κ*γ/L := by
    have h := (lt_div_iff₀ hK').mp hcm
    linarith
  have hm : ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^(-κ*γ/L+c*K/2) < B :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (minor_arc_eventually_small C hB hce)
  obtain ⟨Nm, hm'⟩ := eventually_atTop.1 hm
  let N₀ := max 1 (max Nb (max Nc Nm))
  have hN₀ : 1 ≤ N₀ := le_max_left _ _
  have hNb : Nb ≤ N₀ := by dsimp [N₀]; omega
  have hNc : Nc ≤ N₀ := by dsimp [N₀]; omega
  have hNm : Nm ≤ N₀ := by dsimp [N₀]; omega
  apply powerSaving_of_count_comparison Δ hN₀ hc hb R
    (fun N h ↦ (hmodel N (hNb.trans_lt h)).1) (fun N h ↦ (hmodel N (hNb.trans_lt h)).2)
  intro N hlarge A hAB hA
  let α := (A.card:ℝ)/(N:ℝ)^d
  let Z := α^K*(N:ℝ)^(countExponent K d)
  dsimp only
  intro hbad hind
  have hpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hα : (N:ℝ)^(-c) ≤ α := by
    rw [Real.rpow_neg hpos.le, inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hpos c)]
    exact (Real.one_le_rpow (by exact_mod_cast hN₀) hc.le).trans (le_of_lt hbad)
  have hZ : 0 ≤ Z := by dsimp [Z, α]; positivity
  have hloss : C*((N:ℝ)^κ)^(-(γ/L))*α^(-((K:ℝ)/2)) ≤ B := calc
    _ = C*(((N:ℝ)^κ)^(-(γ/L))*α^(-((K:ℝ)/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (minor_arc_density_absorption hpos hα hK'.le) hC
    _ ≤ _ := (hm' N (hNm.trans hlarge.le)).le
  have hmain := ha N₀ hNc N hlarge A hAB hA hbad hind
  have h := count_comparison_of_arc_bounds Δ N (R N) A α ((N:ℝ)^κ) (B*Z)
    (fun j hj ↦ (hmain j hj).1)
    (fun j hj ↦ (hmain j hj).2.trans (mul_le_mul_of_nonneg_right
      (by simpa only [mul_assoc] using hloss) hZ))
  apply h.trans_eq
  dsimp [Z,B]
  field_simp [hK'.ne']
  ring


/-- The explicit-rate form of the Section 9 induction. -/
theorem powerSaving_of_major_minor {K d Nb : ℕ} (Δ : Fin K → Point d) (hK : 3 ≤ K)
    {b C κ γ cmax : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hκ : 0 < κ) (hγ : 0 < γ)
    (hmax : 0 < cmax) (R : ℕ → ℕ) (err : ℝ → ℝ)
    (herr : Tendsto err (𝓝[>] 0) (𝓝 0))
    (hmodel : ∀ N > Nb, 0 < R N ∧
      b*(N:ℝ)^(countExponent K d) ≤ weightedCount Δ N (R N) (fun _ _ ↦ 1))
    (harcs : ∀ c : ℝ, 0 < c → c < cmax → ∃ Nc : ℕ, ∀ N₀ : ℕ, Nc ≤ N₀ →
      ∀ N > N₀, ∀ A : Finset (Point d), A ⊆ box d N → ¬HasSimilarCopy Δ A →
        let α := (A.card:ℝ)/(N:ℝ)^d
        let Q := (N:ℝ)^κ
        let Z := α^K*(N:ℝ)^(countExponent K d)
        (N₀:ℝ)^c < α*(N:ℝ)^c → SmallerScaleBound Δ ((N₀:ℝ)^c) c N → ∀ j < K,
          let F : Fin K → Point d → ℝ := balancedInputs (fun _ ↦ indicatorWeight A) (fun _ _ ↦ α) j
          ‖arcContribution Δ N (R N) F (torusMajorArcs Q (R N))‖ ≤ err c * Z ∧
          ‖arcContribution Δ N (R N) F (torusMajorArcs Q (R N))ᶜ‖ ≤
            C*(Q^(-(γ/(K.choose 2:ℝ))) * α^(-((K:ℝ)/2)))*Z) : PowerSaving Δ := by
  apply powerSaving_of_eventually_small_arcs Δ hK hb hC hκ hγ R hmodel
  intro ε hε
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hid).2 cmax hmax,
    (tendsto_order.mp herr).2 ε hε] with c hc hcm he
  obtain ⟨Nc,ha⟩ := harcs c hc hcm
  refine ⟨Nc, ?_⟩
  intro N₀ hNc N hlarge A hAB hA
  dsimp only
  intro hbad hind j hj
  have h := ha N₀ hNc N hlarge A hAB hA hbad hind j hj
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right he.le (by positivity)), h.2⟩

end
end LottTheorems.Simplex
