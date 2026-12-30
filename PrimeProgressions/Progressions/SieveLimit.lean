import Progressions.SieveKernel
import Progressions.BadPrimeProduct

/-! Uniform integrability and the limiting main term on each pair
of frequencies. Pass to arbitrary bounded system sizes by taking
a finite product of the same two-dimensional integral. -/
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section
namespace Progressions.Selberg

abbrev Plane := ℝ × ℝ
def envelope (n : ℕ) (x : ℝ) := (1 + ‖x‖)^n * ‖ψ x‖
def component (f : Plane → ℂ) (v : Plane) := ψ v.1 * ψ v.2 * f v

theorem envelope_integrable (n : ℕ) : Integrable (envelope n) := by
  have h := (ψ.integrable.norm.add (ψ.integrable_pow_mul MeasureTheory.volume n)).const_mul
    ((2:ℝ)^(n-1))
  refine h.mono' (Continuous.aestronglyMeasurable (by unfold envelope; fun_prop)) ?_
  filter_upwards with t
  rw [envelope,Real.norm_of_nonneg (by positivity)]
  have he := mul_le_mul_of_nonneg_right
    (add_pow_le (by norm_num : (0:ℝ) ≤ 1) (norm_nonneg t) n) (norm_nonneg (ψ t))
  simp only [one_pow] at he
  exact he.trans_eq (by simp only [Pi.add_apply]; ring)

theorem component_bounds {f : ℕ → Plane → ℂ} {A : ℝ} {n : ℕ}
    (hc : ∀ᶠ X in atTop, Continuous (f X))
    (hb : ∀ᶠ X in atTop, ∀ v, ‖f X v‖ ≤ A * (1+‖v.1‖)^n * (1+‖v.2‖)^n)
    (hl : ∀ v, Tendsto (fun X => f X v) atTop (𝓝 (core v))) :
    Tendsto (fun X => ∫ v, component (f X) v) atTop (𝓝 1) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X in atTop, Integrable (component (f X)) ∧
        (∫ v, ‖component (f X) v‖) ≤ C := by
  let g : Plane → ℝ := fun v => A * (envelope n v.1 * envelope n v.2)
  have hi : Integrable g :=
    ((envelope_integrable n).mul_prod (envelope_integrable n)).const_mul A
  have hm : ∀ᶠ X in atTop, AEStronglyMeasurable (component (f X)) MeasureTheory.volume := by
    filter_upwards [hc] with X hx
    apply Continuous.aestronglyMeasurable
    unfold component
    fun_prop
  have he : ∀ᶠ X in atTop, ∀ᵐ v, ‖component (f X) v‖ ≤ g v := by
    filter_upwards [hb] with X hx
    filter_upwards with v
    rw [component,norm_mul,norm_mul]
    apply (mul_le_mul_of_nonneg_left (hx v) (by positivity : 0 ≤ ‖ψ v.1‖ * ‖ψ v.2‖)).trans
    exact le_of_eq (by unfold g envelope; ring)
  constructor
  · rw [← limiting_integral]
    refine tendsto_integral_filter_of_dominated_convergence g hm he hi ?_
    filter_upwards with v
    exact (hl v).const_mul _
  refine ⟨max 1 (∫ v, g v),le_max_left _ _,?_⟩
  filter_upwards [hm,he] with X hX hX'
  have h := hi.mono' hX hX'
  exact ⟨h,(integral_mono_ae h.norm hi hX').trans (le_max_right _ _)⟩

variable {α : Type} [Fintype α] {C B : ℝ} {K : ℕ}

/-- The joint integral differs from the product of scalar integrals
by at most B times the product of the L¹ norms. -/
theorem product_error {F : (α → Plane) → ℂ} {f : Plane → ℂ} (hi : Integrable F)
    (hi' : Integrable f) (hb : ∀ t, ‖F t - ∏ i, f (t i)‖ ≤ B * ∏ i, ‖f (t i)‖) :
    ‖(∫ t, F t) - (∫ v, f v)^Fintype.card α‖ ≤ B * (∫ v, ‖f v‖)^Fintype.card α := by
  have hip := Integrable.fintype_prod (μ:=fun _ => MeasureTheory.volume)
    (f:=fun _ : α => f) (fun _ => hi')
  have hip' := Integrable.fintype_prod (μ:=fun _ => MeasureTheory.volume)
    (f:=fun _ : α => fun v => ‖f v‖) (fun _ => hi'.norm)
  have hu := norm_integral_le_of_norm_le (f:=fun t => F t - ∏ i, f (t i))
    (hip'.const_mul B) (Eventually.of_forall hb)
  change ‖∫ t, F t - ∏ i, f (t i)‖ ≤ ∫ t : α → Plane, B * ∏ i, ‖f (t i)‖ at hu
  rw [integral_sub hi hip,integral_const_mul,
    integral_fintype_prod_volume_eq_prod (fun _ : α => f),
    integral_fintype_prod_volume_eq_prod (fun _ : α => fun v => ‖f v‖)] at hu
  simpa only [prod_const,card_univ] using hu

theorem uniform_error {f : ℕ → Plane → ℂ} {w : ℕ → ℕ}
    (hc : 1 ≤ C) (hi : ∀ᶠ X in atTop, Integrable (f X) ∧ (∫ v, ‖f X v‖) ≤ C)
    (hl : Tendsto (fun X => ∫ v, f X v) atTop (𝓝 1))
    (hw : Tendsto w atTop atTop) (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      ∀ {α : Type} [Fintype α], Fintype.card α ≤ K →
      ∀ (F : (α → Plane) → ℂ) (b : ℝ), Integrable F → 0 ≤ b →
      (∀ t, ‖F t - ∏ i, f X (t i)‖ ≤
        (Real.exp (cost K * (squareTail (w X) + b)) - 1) * ∏ i, ‖f X (t i)‖) →
      ‖(∫ t, F t) - 1‖ ≤ ε + A * (Real.exp (A * b) - 1) := by
  let A := max (cost K) (2*C^K)
  have hd : cost K ≤ A := le_max_left _ _
  have hd' : 2*C^K ≤ A := le_max_right _ _
  have hp := (cost_pos K).trans_le hd
  have hc' : 0 < C := zero_lt_one.trans_le hc
  let r := fun X => Real.exp (cost K * squareTail (w X))
  have hr : Tendsto r atTop (𝓝 1) := by
    have ht := ((squareTail_zero.comp hw).const_mul (cost K)).rexp
    rwa [mul_zero,Real.exp_zero] at ht
  refine ⟨A,hp.le,?_⟩
  intro ε he
  have hsmall : ∀ᶠ X : ℕ in atTop, (r X - 1) * C^K ≤ ε/2 := by
    have ht := (hr.sub_const 1).mul_const (C^K)
    rw [sub_self,zero_mul] at ht
    exact ht.eventually (ge_mem_nhds (by positivity))
  have hpow : ∀ᶠ X in atTop, ∀ j ∈ Iic K, ‖(∫ v, f X v)^j - 1‖ ≤ ε/2 := by
    apply (eventually_all_finset _).mpr
    intro j _
    have ht := ((hl.pow j).sub_const 1).norm
    rw [one_pow,sub_self,norm_zero] at ht
    exact ht.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hi,hr.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2)),
    hsmall,hpow] with X hi' hr' hs ht
  intro α inst hK F b hF hb he'
  have hn : (∫ v, ‖f X v‖)^Fintype.card α ≤ C^K :=
    (pow_le_pow_left₀ (integral_nonneg (fun _ => norm_nonneg _)) hi'.2 _).trans
      (pow_le_pow_right₀ hc hK)
  have hz := product_error hF hi'.1 he'
  have hpos : 0 ≤ Real.exp (cost K * (squareTail (w X) + b)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (cost_pos _).le
      (add_nonneg (squareTail_nonneg _) hb)))
  have htri := dist_triangle (∫ t, F t) ((∫ v, f X v)^Fintype.card α) 1
  simp only [dist_eq_norm] at htri
  refine htri.trans
    ((add_le_add (hz.trans (mul_le_mul_of_nonneg_left hn hpos)) (ht _ (mem_Iic.mpr hK))).trans ?_)
  have ht' : r X * C^K ≤ A :=
    (mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ C^K)).trans hd'
  have hx := mul_le_mul ht'
    (sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd hb)) le_rfl)
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (cost_pos K).le hb))) hp.le
  rw [mul_add,Real.exp_add]
  unfold r at hx hs
  linarith

end Progressions.Selberg
