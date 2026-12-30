import Progressions.PSZMixDiag

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace Classical ENNReal
noncomputable section
namespace Progressions.PSZ.Mix.Rel

variable {Ω : Type*} {u : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {F G : Ω × Ω → ℝ} {r : R} {C : ℝ}


variable [IsProbabilityMeasure μ] [StandardBorelSpace Ω]

lemma diag_pair {s : R} (hF : Good T.square F) (hG : Good T.square G) :
    ⟪hilb T.square (F ∘ T.diag s), hilb T.square (G ∘ T.diag s)⟫ =
      ⟪hilb T.square F, hilb T.square G⟫ := by
  rw [← hilb_comp hF (square_inv T s),← hilb_comp hG (square_inv T s)]
  exact (Lp.compMeasurePreservingₗᵢ (E:=ℝ) (p:=2) ℝ _ (square_inv T s)).inner_map_map _ _

variable {T}

lemma Projects.shifted_test (h : Projects T r F G) (hF : Good T.square F)
    (hG : Good T.square G) (g : R) (v : Lp ℝ 2 T.square) :
    Tendsto (fun N => av N fun n =>
      ⟪hilb T.square (F ∘ T.diag (n • r + g)),v⟫) atTop
        (𝓝 ⟪hilb T.square (G ∘ T.diag g),v⟫) := by
  let L := Lp.compMeasurePreservingₗᵢ (E:=ℝ) (p:=2) ℝ _ (square_inv T g)
  have hl : Tendsto (fun N => L (av N (fun n => hilb T.square (F ∘ T.diag (n • r)))))
      atTop (𝓝 (L (hilb T.square G))) := (L.continuous.tendsto _).comp h
  have h₁ (n : ℕ) : L (hilb T.square (F ∘ T.diag (n • r))) =
      hilb T.square (F ∘ T.diag (n • r + g)) := by
    have he : T.diag (n • r + g) = T.diag (n • r) ∘ T.diag g :=
      funext fun x => diag_add T _ _ x
    rw [he]
    exact hilb_comp (hF.comp (square_inv T _)) (square_inv T _)
  have h₂ : L (hilb T.square G) = hilb T.square (G ∘ T.diag g) := hilb_comp hG (square_inv T _)
  have he (N : ℕ) : L (av N (fun n => hilb T.square (F ∘ T.diag (n • r)))) =
      av N (fun n => hilb T.square (F ∘ T.diag (n • r + g))) := by
    simp only [av,map_smul,map_sum,h₁]
  simp only [he,h₂] at hl
  simpa only [av_inner] using hl.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=v))

lemma Projects.fixed_test (h : Projects T r F G) (hF : Good T.square F)
    {V : Ω × Ω → ℝ} (hV : Good T.square V) (hr : r ∈ fixed T V) :
    ⟪hilb T.square G,hilb T.square V⟫ = ⟪hilb T.square F,hilb T.square V⟫ := by
  unfold Projects at h
  have hl := h.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=hilb T.square V))
  have he (n : ℕ) :
      ⟪hilb T.square (F ∘ T.diag (n • r)),hilb T.square V⟫ =
      ⟪hilb T.square F,hilb T.square V⟫ := by
    have hv : V ∘ T.diag (n • r) = V := funext fun z =>
      fixed_apply T ((fixed T V).nsmul_mem hr n) z
    simpa only [hv] using diag_pair T (s:=n • r) hF hV
  simp only [av_inner,he] at hl
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr'
    ((eventually_gt_atTop 0).mono fun N hN => (av_const hN _).symm))

variable {φ ψ : Ω → ℝ}

/-- Every translated limit has nonnegative pairings with square tensors. -/
lemma Projects.nonneg (h : Projects T r (tensor φ φ) F) (hφ : Good μ φ)
    (hF : Good T.square F) (hψ : Good μ ψ) (g : R) :
    0 ≤ ⟪hilb T.square (F ∘ T.diag g),hilb T.square (tensor ψ ψ)⟫ := by
  apply ge_of_tendsto (h.shifted_test (hφ.tensor T hφ) hF g (hilb T.square (tensor ψ ψ)))
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine (av_const hN (0:ℝ)).symm.trans_le (av_mono ?_)
  intro n _
  rw [diag_tensor,square_pair T hψ (hφ.act T _)]
  exact sq_nonneg _

omit [StandardBorelSpace Ω] in
lemma l1_le_hilb (hφ : Good μ φ) : l1 μ φ ≤ ‖hilb μ φ‖ := by
  have hs : Good μ (signWeight φ) :=
    ⟨Measurable.ite (measurableSet_le measurable_const hφ.1) measurable_const measurable_const,
       1,le_rfl,Eventually.of_forall fun x => by unfold signWeight; split <;> simp⟩
  have hb : Bdd μ (signWeight φ) 1 :=
    Eventually.of_forall fun x => by unfold signWeight; split <;> simp
  rw [← sign_mean,← hilb_pair hφ hs]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hilb_bound hs zero_le_one hb)))

lemma av_sq_le {v : ℕ → ℝ} {N : ℕ} (hN : 0 < N) :
    av N v ^ 2 ≤ av N (fun n => v n ^ 2) := by
  let m := av N v
  have he : 0 ≤ av N (fun n => v n ^ 2 - (2*m) * v n + m^2) := by
    refine (av_const hN (0:ℝ)).symm.trans_le (av_mono ?_)
    intro i _
    nlinarith [sq_nonneg (v i - m)]
  rw [av_add,av_sub,av_mul,av_const hN] at he
  unfold m at he
  linarith

/-- The weak mixing criterion in the direction r. -/
def MixesAlong (T : System R μ) (r : R) (φ : Ω → ℝ) : Prop :=
  Tendsto (fun H => av H (fun h => l1 μ (T.proj (φ * T.act (h • r) φ)))) atTop (𝓝 0)

lemma Projects.positive (h : Projects T r (tensor φ φ) F) (hφ : Good μ φ)
    (hw : ¬ MixesAlong T r φ) :
    0 < ⟪hilb T.square F,hilb T.square (tensor φ φ)⟫ := by
  unfold Projects at h
  have hl := h.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=hilb T.square (tensor φ φ)))
  simp only [av_inner] at hl
  by_contra! hh
  apply hw
  rw [MixesAlong,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,hl.eventually_lt_const
    (hh.trans_lt (show 0 < ε^2 by positivity))] with N hN hn
  rw [dist_zero_right,Real.norm_eq_abs]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [sq_abs]
  apply (av_sq_le hN).trans_lt
  refine lt_of_le_of_lt (av_mono ?_) hn
  intro n _
  rw [diag_tensor,square_pair T hφ (hφ.act T _)]
  exact pow_le_pow_left₀ l1_nonneg (l1_le_hilb ((hφ.mul (hφ.act T _)).proj T)) 2

end Progressions.PSZ.Mix.Rel
