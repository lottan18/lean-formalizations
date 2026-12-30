import Progressions.PSZMixWitness

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace Classical ENNReal
noncomputable section
namespace Progressions.PSZ.Mix.Rel

variable {Ω : Type*} {u : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
  {R : Type} [CommRing R] (T : System R μ) {F G : Ω × Ω → ℝ} {r : R} {C : ℝ}



/-- A finite family approximates all the translates along H in L¹.
Which member is used can depend on the base point. -/
def Templates (H : AddSubgroup R) (φ : Ω → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (ψ : Fin K → Ω → ℝ), (∀ i, Good μ (ψ i)) ∧
    ∀ g ∈ H, ∃ χ : Ω → Fin K, Measurable[T.base] χ ∧
      (∫ x, |φ (T.move g x) - ψ (χ x) x| ∂μ) ≤ ε

variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {ψ : I → Ω → ℝ} {χ : Ω → I}

def select (ψ : I → Ω → ℝ) (χ : Ω → I) (x : Ω) := ψ (χ x) x

omit m [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma select_eq (ψ : I → Ω → ℝ) (χ : Ω → I) :
    select ψ χ = ∑ i, ψ i * ind {x | χ x = i} := by
  ext x
  simp [select,Finset.sum_apply,ind,Set.indicator,mul_ite]

lemma good_select (hψ : ∀ i, Good μ (ψ i)) (hχ : Measurable χ) :
    Good μ (select ψ χ) := by
  obtain ⟨B,hB,hb⟩ := Good.uniform univ hψ
  refine ⟨?_,B,hB,?_⟩
  · rw [select_eq]
    rw [← show (fun x => ∑ i, (ψ i * ind {x | χ x = i}) x) =
        ∑ i, ψ i * ind {x | χ x = i} by ext x; rw [Finset.sum_apply]]
    apply univ.measurable_sum
    intro i _
    exact (hψ i).1.mul (good_ind (μ:=μ) _ (hχ (measurableSet_singleton i))).1
  · have he : ∀ᵐ x ∂μ, ∀ i : I, |ψ i x| ≤ B :=
      ae_all_iff.mpr fun i => hb i (mem_univ i)
    exact Eventually.mono he fun x hx => hx (χ x)

variable [IsProbabilityMeasure μ]

lemma proj_select (hψ : ∀ i, Good μ (ψ i)) (hχ : Measurable[T.base] χ) :
    T.proj (select ψ χ) =ᵐ[μ] select (T.proj ∘ ψ) χ := by
  rw [select_eq,select_eq]
  have hm (i : I) : MeasurableSet[T.base] {x | χ x = i} := hχ (measurableSet_singleton i)
  have hg (i : I) := (hψ i).mul (good_ind (μ:=μ) _ (T.le _ (hm i)))
  refine (condExp_finsetSum (fun i _ => (hg i).int) T.base).trans ?_
  have he : ∀ᵐ x ∂μ, ∀ i : I, T.proj (ψ i * ind {x | χ x = i}) x =
      (T.proj (ψ i) * ind {x | χ x = i}) x := by
    refine ae_all_iff.mpr fun i => ?_
    exact condExp_mul_of_stronglyMeasurable_right
      (measurable_const.indicator (hm i)).stronglyMeasurable (hg i).int (hψ i).int
  filter_upwards [he] with x hx
  simp only [Finset.sum_apply]
  exact sum_congr rfl fun i _ => hx i

variable {φ a b c : Ω → ℝ} {B : ℝ}

lemma mean_square (ha : Good μ a) :
    ‖hilb μ a‖ ^ 2 = ∫ x, (a x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,hilb_pair ha ha]
  simp only [mean,Pi.mul_apply,sq]

lemma int_square (ha : Good μ a) : Integrable (fun x => (a x)^2) μ := by
  simpa only [sq,Pi.mul_def] using (ha.mul ha).int

lemma select_square_le (hψ : ∀ i, Good μ (ψ i)) (hχ : Measurable[T.base] χ)
    (hb : Good μ b) :
    ‖hilb μ (T.proj (select ψ χ * b))‖^2 ≤
      ∑ i, ‖hilb μ (T.proj (ψ i * b))‖^2 := by
  let P i := T.proj (ψ i * b)
  have hP (i) : Good μ (P i) := ((hψ i).mul hb).proj T
  have hc := (good_select hψ (hχ.mono T.le le_rfl)).mul hb
  have he : T.proj (select ψ χ * b) =ᵐ[μ] select P χ :=
    proj_select T (ψ:=fun i => ψ i * b) (fun i => (hψ i).mul hb) hχ
  rw [mean_square (hc.proj T)]
  simp_rw [show ∀ i, ‖hilb μ (T.proj (ψ i * b))‖^2 =
    ∫ x, (P i x)^2 ∂μ from fun i => mean_square (hP i)]
  rw [← integral_finsetSum _ (fun i _ => int_square (hP i))]
  apply integral_mono_ae (int_square (hc.proj T))
    (integrable_finsetSum _ (fun i _ => int_square (hP i)))
  filter_upwards [he] with x hx
  simp only [hx,select]
  exact single_le_sum (fun i _ => sq_nonneg (P i x)) (mem_univ (χ x))

/-- Estimate the loss from replacing a by an L¹ approximation c in
the squared norm of a conditional correlation. No sup norm of c occurs. -/
lemma square_error (ha : Good μ a) (hb : Good μ b) (hc : Good μ c)
    (h₁ : Bdd μ a B) (h₂ : Bdd μ b B) :
    ‖hilb μ (T.proj (a*b))‖^2 ≤
      ‖hilb μ (T.proj (c*b))‖^2 + 2*B^3*l1 μ (a-c) := by
  let A := T.proj (a*b)
  let D := T.proj (c*b)
  have hA : Good μ A := (ha.mul hb).proj T
  have hD : Good μ D := (hc.mul hb).proj T
  have hAB : Bdd μ A (B*B) := (h₁.mul h₂).proj T (ha.mul hb)
  have hle := mean_mul_l1 (hA.mul hb) (ha.sub hc) (hAB.mul h₂)
  have he : mean μ (A*b*(a-c)) = mean μ (A*A) - mean μ (D*A) := by
    rw [show A*b*(a-c) = a*b*A - c*b*A by ring,
      mean_sub ((ha.mul hb).mul hA) ((hc.mul hb).mul hA),
      mean_proj T (ha.mul hb) hA (proj_meas T _),
      mean_proj T (hc.mul hb) hA (proj_meas T _)]
  rw [he] at hle
  have hsq := sq_nonneg ‖hilb μ A - hilb μ D‖
  rw [norm_sub_sq_real,hilb_pair hA hD,← real_inner_self_eq_norm_sq (hilb μ A),
    hilb_pair hA hA] at hsq
  change ‖hilb μ A‖^2 ≤ ‖hilb μ D‖^2 + _
  rw [← real_inner_self_eq_norm_sq,hilb_pair hA hA]
  linarith [(le_abs_self _).trans hle]

end Progressions.PSZ.Mix.Rel
