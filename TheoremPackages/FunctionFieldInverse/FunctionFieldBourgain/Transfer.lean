import FunctionFieldBourgain.Normal
import FunctionFieldBourgain.Oscillation

/-! Section 6. Calderón transference on degree boxes. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset MeasureTheory Filter
open scoped ENNReal Classical
variable {F ι Ω : Type*} [Field F] [Fintype F] [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} {r : ι → ℕ} {C : ℝ≥0∞}

def discreteAvg (r : ι → ℕ) (g : (ι → F[X]) → ℂ) (n : ℕ) (a : ι → F[X]) : ℂ :=
  (↑(Fintype.card F):ℂ)⁻¹ ^ n * ∑ f ∈ ball F n, g (a + momentCurve r f)

/-- The inequality of Theorem 6.1, in squared norm. -/
def DiscreteOsc (F : Type*) [Field F] [Fintype F] (r : ι → ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ (g : (ι → F[X]) → ℂ), (∑' a, ‖g a‖ₑ^2) ≠ ∞ → ∀ τ m,
    ∑' a, oscillation τ m (fun n => discreteAvg r g n a) ≤ C * ∑' a, ‖g a‖ₑ^2

def box (F : Type*) [Field F] [Fintype F] (r : ι → ℕ) (K : ℕ) : Finset (ι → F[X]) :=
  Fintype.piFinset (fun i => ball F (r i * K))

theorem box_card (F : Type*) [Field F] [Fintype F] (r : ι → ℕ) (K : ℕ) :
    (box F r K).card = Fintype.card F ^ (K * ∑ i, r i) := by
  simp only [box,Fintype.card_piFinset,card_ball,prod_pow_eq_pow_sum,← sum_mul]
  rw [Nat.mul_comm K]

theorem box_nonempty (F : Type*) [Field F] [Fintype F] (r : ι → ℕ) (K : ℕ) :
    (box F r K).Nonempty := by
  rw [← card_pos,box_card]
  positivity

theorem box_add_curve (hr : ∀ i, 0 < r i) {n K : ℕ} (hn : n ≤ K)
    {a : ι → F[X]} (ha : a ∈ box F r K) {f : F[X]} (hf : f ∈ ball F n) :
    a + momentCurve r f ∈ box F r K := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have h₁ := Fintype.mem_piFinset.mp ha i
  have h₂ : f^(r i) ∈ ball F (r i*K) := by
    by_cases hz : f = 0
    · rw [hz,zero_pow (hr i).ne',mem_ball,degree_zero]
      exact WithBot.bot_lt_coe _
    rw [mem_ball,degree_eq_natDegree (pow_ne_zero _ hz),natDegree_pow]
    have hf' := mem_ball.mp hf
    rw [degree_eq_natDegree hz] at hf'
    exact WithBot.coe_lt_coe.mpr (Nat.mul_lt_mul_of_pos_left
      ((WithBot.coe_lt_coe.mp hf').trans_le hn) (hr i))
  exact mem_ball.mpr (degree_add_le _ _ |>.trans_lt
    (max_lt (mem_ball.mp h₁) (mem_ball.mp h₂)))

variable (T : Action (ι → F[X]) μ) (g : Ω → ℂ)

def orbitCut (T : Action (ι → F[X]) μ) (r : ι → ℕ)
    (g : Ω → ℂ) (K : ℕ) (x : Ω) (a : ι → F[X]) :=
  if a ∈ box F r K then g (T.act a x) else 0

theorem transfer_id (hr : ∀ i, 0 < r i) {n K : ℕ} (hn : n ≤ K) (x : Ω)
    {a : ι → F[X]} (ha : a ∈ box F r K) :
    T.average (momentCurve r) g n (T.act a x) = discreteAvg r (orbitCut T r g K x) n a := by
  unfold Action.average discreteAvg
  congr 1
  apply sum_congr rfl
  intro f hf
  rw [orbitCut,if_pos (box_add_curve hr hn ha hf),← T.add,add_comm]

theorem transfer_point (hr : ∀ i, 0 < r i) (hd : DiscreteOsc F r C)
    (τ : Times) (m : ℕ) (x : Ω) :
    ∑ a ∈ box F r (τ.t m), oscillation τ m
      (fun n => T.average (momentCurve r) g n (T.act a x)) ≤
    C * ∑ a ∈ box F r (τ.t m), ‖g (T.act a x)‖ₑ^2 := by
  let Φ := orbitCut T r g (τ.t m) x
  have hs : ∑' a, ‖Φ a‖ₑ^2 = ∑ a ∈ box F r (τ.t m), ‖g (T.act a x)‖ₑ^2 := by
    rw [tsum_eq_sum (s:=box F r (τ.t m)) (fun a ha => by simp [Φ,orbitCut,ha])]
    exact sum_congr rfl (fun a ha => by simp [Φ,orbitCut,ha])
  rw [← hs]
  have hφ : ∑' a, ‖Φ a‖ₑ^2 ≠ ∞ := by
    rw [hs]
    exact ENNReal.sum_ne_top.mpr (fun a _ => by finiteness)
  apply le_trans _ (hd Φ hφ τ m)
  apply le_trans _ (ENNReal.sum_le_tsum (box F r (τ.t m)))
  exact le_of_eq (sum_congr rfl fun a ha => osc_congr fun n hn => transfer_id T g hr hn x ha)

theorem transfer (hr : ∀ i, 0 < r i) (hd : DiscreteOsc F r C) (hg : MemLp g 2 μ) :
    OscBound μ (T.average (momentCurve r) g) (C * energy μ g) := by
  intro τ m
  let s := box F r (τ.t m)
  let O (x : Ω) := oscillation τ m (fun n => T.average (momentCurve r) g n x)
  have hh := lintegral_mono (μ:=μ) (transfer_point T g hr hd τ m)
  have ha (a : ι → F[X]) := hg.comp_measurePreserving (T.mp a)
  have h₁ (a : ι → F[X]) : AEMeasurable (fun x => O (T.act a x)) μ := by
    apply osc_meas
    intro n
    have he (x : Ω) : T.average (momentCurve r) g n (T.act a x) =
        T.average (momentCurve r) (g ∘ T.act a) n x := by
      simp only [Action.average,Function.comp_apply,T.commute _ a]
    simp_rw [he]
    exact T.average_measurable _ (ha a) _
  have h₂ (a : ι → F[X]) : AEMeasurable (fun x => ‖g (T.act a x)‖ₑ^2) μ :=
    (ha a).aemeasurable.enorm.pow_const _
  have h₃ : AEMeasurable (fun x => ∑ a ∈ s, ‖g (T.act a x)‖ₑ^2) μ :=
    Finset.aemeasurable_fun_sum _ (fun a _ => h₂ a)
  change ∫⁻ x, ∑ a ∈ s, O (T.act a x) ∂μ ≤ ∫⁻ x, C * ∑ a ∈ s, ‖g (T.act a x)‖ₑ^2 ∂μ at hh
  rw [lintegral_finsetSum' _ (fun a _ => h₁ a), lintegral_const_mul'' C h₃,
    lintegral_finsetSum' _ (fun a _ => h₂ a)] at hh
  simp_rw [T.lintegral_act _ O,T.lintegral_act _ (fun x => ‖g x‖ₑ^2),
    sum_const,nsmul_eq_mul] at hh
  rw [mul_left_comm] at hh
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast (box_nonempty F r (τ.t m)).card_pos.ne')
    (by finiteness)).mp hh

end FunctionFieldBourgain
