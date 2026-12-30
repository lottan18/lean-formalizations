import FunctionFieldBourgain.Unconditional

/-! # Theorem numbers of arXiv:2605.28997v1

For Theorem 2 we take the supremum over finite lists of positive scales
and use the usual L² norm. We pass from the squared form in the body of
the proof by taking square roots. The constants are positive reals.
-/
noncomputable section
universe v u
namespace FunctionFieldBourgain.Arxiv
open Polynomial Finset Function MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type u} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]

structure Partition (m : ℕ) where
  n : Fin (m+1) → ℕ
  pos : ∀ j, 0 < n j
  strict : StrictMono n

theorem extend {m : ℕ} (a : Partition m) :
    ∃ τ : Times, ∀ i : Fin (m+1), τ.t i = a.n i := by
  let t := fun i => if h : i ≤ m then a.n ⟨i,Nat.lt_succ_of_le h⟩ else a.n (Fin.last m) + (i-m)
  have hpos (i : ℕ) : 0 < t i := by
    dsimp [t]
    split
    · exact a.pos _
    · exact Nat.add_pos_left (a.pos _) _
  have hmono : StrictMono t := by
    apply strictMono_nat_of_lt_succ
    intro i
    rcases lt_trichotomy i m with h|h|h
    · rw [show t i = a.n ⟨i,Nat.lt_succ_of_le h.le⟩ by simp [t,h.le],
          show t (i+1) = a.n ⟨i+1,Nat.succ_lt_succ h⟩ by simp [t,show i+1 ≤ m from h]]
      exact a.strict (show (⟨i,Nat.lt_succ_of_le h.le⟩ : Fin (m+1)) < ⟨i+1,Nat.succ_lt_succ h⟩ from Nat.lt_succ_self _)
    · subst i
      simp [t,Fin.last]
    · simp only [t,dif_neg (not_le.mpr h),dif_neg (show ¬i+1 ≤ m by omega)]
      omega
  refine ⟨⟨t,hpos,hmono⟩,fun i => ?_⟩
  change t i = _
  rw [show t i = a.n ⟨i,i.isLt⟩ by unfold t; rw [dif_pos (Nat.le_of_lt_succ i.isLt)]]

/-- Integral inside the oscillation inequality, before taking square roots. -/
def finiteOsc (μ : Measure Ω) (A : ℕ → Ω → ℂ) {m : ℕ} (a : Partition m) : ℝ≥0∞ :=
  ∫⁻ x, ∑ j : Fin m, ⨆ n ∈ Ico (a.n j.castSucc) (a.n j.succ),
    ‖A n x - A (a.n j.succ) x‖ₑ^2 ∂μ

theorem finiteOsc_le {A : ℕ → Ω → ℂ} {B : ℝ≥0∞} (h : OscBound μ A B)
    {m : ℕ} (a : Partition m) : finiteOsc μ A a ≤ B := by
  obtain ⟨τ,hτ⟩ := extend a
  apply le_trans _ (h τ m)
  apply lintegral_mono
  intro x
  change (∑ j : Fin m, block (a.n j.castSucc) (a.n j.succ) (fun n => A n x)) ≤
    oscillation τ m (fun n => A n x)
  rw [oscillation,sum_fin_eq_sum_range]
  exact le_of_eq (sum_congr rfl fun j hj => by
    rw [dif_pos (mem_range.mp hj),← hτ,← hτ]
    rfl)

theorem norm_two (μ : Measure Ω) (g : Ω → ℂ) :
    eLpNorm g 2 μ = energy μ g ^ (1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num [energy,ENNReal.rpow_two]

/-- The four conclusions in their order in Theorem 2. -/
def Bounds (μ : Measure Ω) (g : Ω → ℂ) (A : ℕ → Ω → ℂ) (C D : ℝ) : Prop :=
  (⨆ m : ℕ, ⨆ a : Partition m, finiteOsc μ A a ^ (1/2:ℝ)) ≤
    ENNReal.ofReal C * eLpNorm g 2 μ ∧
  (∫⁻ x, ⨆ n : ℕ, ⨆ _ : 0 < n, ‖A n x‖ₑ^2 ∂μ) ^ (1/2:ℝ) ≤
    ENNReal.ofReal D * eLpNorm g 2 μ ∧
  (∀ᵐ x ∂μ, ∃ c : ℂ, Tendsto (fun n => A n x) atTop (𝓝 c)) ∧
  ∃ g₀ : Ω → ℂ, MemLp g₀ 2 μ ∧
    Tendsto (fun n => eLpNorm (A n - g₀) 2 μ) atTop (𝓝 0)

/-- Uniform oscillation, maximal inequality, almost everywhere convergence
and convergence in norm. Zero and constant polynomials are allowed as well. -/
theorem theorem_2 {ℓ : ℕ} (P : Fin ℓ → Polynomial F[X]) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
        (T : Fin ℓ → Action F[X] μ), CommuteActions T →
        ∀ g : Ω → ℂ, MemLp g 2 μ → Bounds μ g (jointAverage P T g) C D := by
  obtain ⟨C,D,hC,hC',hD,hD',h⟩ := Unconditional.theorem_1_2.{v} P
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  have hc := ENNReal.rpow_ne_top_of_nonneg hp hC'
  have hd := ENNReal.rpow_ne_top_of_nonneg hp hD'
  refine ⟨(C^(1/2:ℝ)).toReal,(D^(1/2:ℝ)).toReal,
    ENNReal.toReal_pos (ENNReal.rpow_pos_of_nonneg hC hp).ne' hc,
    ENNReal.toReal_pos (ENNReal.rpow_pos_of_nonneg hD hp).ne' hd,?_⟩
  intro Ω _ μ _ T hT g hg
  obtain ⟨ho,hm,ha,g₀,hg₀,ht⟩ := h Ω μ T hT g hg
  refine ⟨iSup_le fun m => iSup_le fun a => ?_,?_,ha,g₀,hg₀,?_⟩
  · rw [ENNReal.ofReal_toReal hc,norm_two,← ENNReal.mul_rpow_of_nonneg _ _ hp]
    exact ENNReal.rpow_le_rpow (finiteOsc_le ho a) hp
  · rw [ENNReal.ofReal_toReal hd,norm_two,← ENNReal.mul_rpow_of_nonneg _ _ hp]
    exact ENNReal.rpow_le_rpow hm hp
  · simp_rw [norm_two]
    have ht' := (ENNReal.continuous_rpow_const (y:=1/2)).continuousAt.tendsto.comp ht
    rw [ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2)] at ht'
    exact ht'

alias theorem_3 := Unconditional.theorem_4_2
alias theorem_4 := Unconditional.theorem_5_6
alias theorem_5 := Unconditional.discrete
alias theorem_6 := llw
alias theorem_7 := epsilonfree
alias corollary_C_1 := Unconditional.corollary_C_2

end FunctionFieldBourgain.Arxiv
