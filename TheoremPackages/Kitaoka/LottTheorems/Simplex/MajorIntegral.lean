import LottTheorems.Simplex.MajorScale

/-! Uniform smallness on the union of all major boxes. -/
namespace LottTheorems.Simplex
open MeasureTheory Filter Finset Topology SimplexDensity.LatticeCount
noncomputable section
variable {K d B N n : ℕ}

def majorRatio (K N : ℕ) (c : ℝ) (n : ℕ) (θ : SimplexEdge K → ℝ) : ℝ :=
  (N:ℝ) / gridSide (K.choose 2) c N (majorParameter N n θ)

theorem majorRatio_bounds {c : ℝ} (hc : 0 < c) (hn : 0 < N) (n : ℕ) (θ : SimplexEdge K → ℝ)
    (hlarge : 2 ≤ c*N/(majorParameter N n θ)^(K.choose 2+3)) :
    0 < majorRatio K N c n θ ∧
    majorRatio K N c n θ ≤ (2/c)*(majorParameter N n θ)^(K.choose 2+3) := by
  have ht : 1 ≤ majorParameter N n θ := by
    apply one_le_mul_of_one_le_of_one_le
    · simp
    · exact le_add_of_nonneg_right (by positivity)
  have hg : 0 < gridSide (K.choose 2) c N (majorParameter N n θ) := (gridSide_bounds _ hlarge).1
  exact ⟨div_pos (by positivity) (by positivity),
    (gridSide_scale (K.choose 2) hc (Nat.cast_pos.mpr hn) ht (by norm_num : (0:ℝ) ≤ 1) ht hlarge).1⟩

def BoxComparison (K d B N : ℕ) (κ c : ℝ)
    (f : UnitAddTorus (SimplexEdge K) → ℝ) : Prop :=
  ∀ n ∈ majorDenominators N κ, ∀ a ∈ primitiveNumerators (SimplexEdge K) n,
    ∀ θ ∈ angleBox (majorRadius B N κ n),
      f (edgeTorus θ + rationalCenter a) ≤
        densityMultiplier K c (majorRatio K N c n θ)*boxMajorWeight K d N n a θ +
        c/(majorParameter N n θ)^(K.choose 2+2)

set_option maxHeartbeats 800000 in
theorem major_integral_small (model : BalancedMatrixBound K) (hK : 2 ≤ K) (hd : 4*K+4 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ (B N : ℕ) (κ : ℝ), MajorScale K B N κ c →
      ∀ f : UnitAddTorus (SimplexEdge K) → ℝ, Continuous f → (∀ β, 0 ≤ f β) →
        BoxComparison K d B N κ c f →
        (∫ β in torusMajorArcs ((N:ℝ)^κ) (↑(N/B : ℕ) : ℝ), f β) ≤
          ε*((N:ℝ)^(2*K.choose 2))⁻¹ := by
  obtain ⟨M,hM,hm⟩ := weighted_major_moment model hK hd
  let D := (∑' n : ℕ, 1/((n:ℝ)+1)^2)*(∫ θ, displacementProfile (SimplexEdge K) 1 θ)
  let δ := ε/(M+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδ' : δ*M < ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  have he : ∀ᶠ c : ℝ in 𝓝[>] 0, δ*M+c*D ≤ ε := by
    have ht : Continuous (fun c : ℝ => δ*M+c*D) := by fun_prop
    have hh := ht.continuousWithinAt (x := 0) (s := Set.Ioi 0)
    exact (hh.eventually (gt_mem_nhds (by simpa using hδ' : δ*M+0*D < ε))).mono
      fun _ h => h.le
  have hγ : 0 < minorGamma K d := (minor_cut_gamma_pos hK hd).1
  have hKr : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  filter_upwards [major_boxes_small (SimplexEdge K) hKr hγ hδ,he,self_mem_nhdsWithin] with c hsum hεc hc
  intro B N κ hscale f hf hf0 hpt
  have hn := hscale.1
  let S := majorDenominators N κ
  let r := majorRadius B N κ
  let A := primitiveNumerators (SimplexEdge K)
  let U (n : ℕ) (a : SimplexEdge K → ZMod (n+1)) (θ : SimplexEdge K → ℝ) :=
    f (edgeTorus θ + rationalCenter a)
  have h₁ := integral_torusMajorArcs_le_primitive_boxes
    (show 0 ≤ (N:ℝ)^κ by positivity) (R := ↑(N/B : ℕ))
    (fun n h => (hscale.2 n h).2.2.1) f
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hf0
  have hs := hsum N M (by positivity) S A (fun n _ => angleBox (r n)) U
    (boxMajorWeight K d N) (fun n _ => majorRatio K N c n)
  dsimp only at hs
  rw [card_ordered_edges] at hs
  have h₂ := hs (fun _ _ _ _ => measurableSet_angleBox _)
    (fun n hn a _ => (hf.comp (continuous_edgeTorus.add continuous_const)).continuousOn.integrableOn_compact
      (compact_angleBox (hscale.2 n hn).1))
    (fun n hn a _ => (continuous_major_weight hK hd N n a).continuousOn.integrableOn_compact
      (compact_angleBox (hscale.2 n hn).1))
    (fun n hn' a ha θ hθ => by
      obtain ⟨h₀,h₁'⟩ := majorRatio_bounds (show 0 < c from hc) hn n θ ((hscale.2 n hn').2.2.2 θ hθ)
      exact ⟨boxMajorWeight_nonneg _ _ _ _ _ _,h₀,h₁',hpt n hn' a ha θ hθ⟩)
    (hm N hn S r (fun n hn => ⟨(hscale.2 n hn).1,(hscale.2 n hn).2.1⟩))
  exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right hεc (by positivity)))

end
end LottTheorems.Simplex
