import GroupIntersective.BumpStages

/-! Passage to the infinite convolution. Each tail is continuous,
and removing one interval average lowers the differentiability
needed by one. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped ContDiff Topology
namespace GroupIntersective.Cutoff

theorem tails_small (k : ℕ) :
    Tendsto (fun m : ℕ => 8 * radius (k+m)) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => k+m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m k) tendsto_id
  simpa using (radius_limit.comp h).const_mul 8

theorem stage_exists (k : ℕ) (x : ℝ) :
    ∃ c : ℝ, Tendsto (fun m => stage k m x) atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε he
  obtain ⟨N,hN⟩ := ((tails_small k).eventually (gt_mem_nhds he)).exists
  refine ⟨N,fun m hm => ?_⟩
  rw [Real.dist_eq]
  exact (stage_cauchy_bound k N m hm x).trans_lt hN

def weight (k : ℕ) (x : ℝ) : ℝ := (stage_exists k x).choose

theorem stage_limit (k : ℕ) (x : ℝ) :
    Tendsto (fun m => stage k m x) atTop (𝓝 (weight k x)) :=
  (stage_exists k x).choose_spec

theorem weight_error (k n : ℕ) (x : ℝ) :
    |weight k x - stage k n x| ≤ 8 * radius (k+n) :=
  le_of_tendsto ((stage_limit k x).sub_const (stage k n x)).abs
    ((eventually_ge_atTop n).mono fun m hm => stage_cauchy_bound k n m hm x)

theorem weight_cont (k : ℕ) : Continuous (weight k) := by
  have hu : TendstoUniformly (stage k) (weight k) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε he
    filter_upwards [(tails_small k).eventually (gt_mem_nhds he)] with m hm x
    rw [Real.dist_eq]
    exact (weight_error k m x).trans_lt hm
  exact hu.continuous (Frequently.of_forall (stage_cont k))

theorem weight_avg (k : ℕ) : weight k = avg (width k) (weight (k+1)) := by
  funext x
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  have ht := (stage_limit k x).comp (tendsto_add_atTop_nat 1)
  refine le_of_tendsto_of_tendsto' (ht.sub_const _).abs (tails_small (k+1)) ?_
  intro n
  change |stage k (n+1) x - avg (width k) (weight (k+1)) x| ≤ _
  rw [stage, abs_sub_comm]
  exact avg_bound (width_pos k) (weight_cont _) (stage_cont _ _)
    fun t _ => weight_error (k+1) n (x+t)

theorem weight_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (weight k) ((weight (k+1) (x+width k) - weight (k+1) (x-width k)) /
      (2*width k)) x := by
  rw [weight_avg k]
  exact avg_deriv (weight_cont _) _ _

theorem weight_smooth (k : ℕ) : ContDiff ℝ ∞ (weight k) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing k with
  | zero => simpa only [Nat.cast_zero,contDiff_zero] using weight_cont k
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (weight_deriv k x).differentiableAt, by simp, ?_⟩
    rw [show deriv (weight k) = _ from funext (fun x => (weight_deriv k x).deriv)]
    exact (((ih (k+1)).comp (contDiff_id.add contDiff_const)).sub
      ((ih (k+1)).comp (contDiff_id.sub contDiff_const))).div_const _

theorem weight_range (k : ℕ) (x : ℝ) : weight k x ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (stage_limit k x) (Eventually.of_forall fun m => stage_range k m x)

theorem weight_support (k : ℕ) : Function.support (weight k) ⊆ Icc 0 1 := by
  intro x hx
  by_contra h
  have he : 7/16 + radius k ≤ |x-1/2| := by
    have := radius_le k
    simp only [mem_Icc,not_and_or,not_le] at h
    rcases h with h | h
    · linarith [neg_le_abs (x-1/2)]
    · linarith [le_abs_self (x-1/2)]
  exact hx (tendsto_nhds_unique (stage_limit k x)
    (by simp only [stage_zero k _ he]; exact tendsto_const_nhds))

theorem weight_lower (k : ℕ) (x : ℝ) (hx : x ∈ Icc (1/4:ℝ) (3/4)) :
    1/2 ≤ weight k x := by
  have he : tent x = 1 := by
    have h : |x-1/2| ≤ 1/4 := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
    rw [tent,min_eq_left (by linarith),max_eq_right zero_le_one]
  have h := weight_error k 0 x
  rw [stage,he,Nat.add_zero] at h
  linarith [(abs_le.mp h).1,radius_le k]

end GroupIntersective.Cutoff
