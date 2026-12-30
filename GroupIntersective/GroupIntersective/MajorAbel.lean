import GroupIntersective.Minor

/-! Section 9. Abel summation in a single class, with the complex
weight G and the sums of f' from Proposition 7.2. -/
noncomputable section
open Real Polynomial Finset MeasureTheory GroupIntersective.Sieve
open scoped Classical
namespace GroupIntersective

def classSum (f : ℤ[X]) (P : ℤ → Prop) (G : ℝ → ℂ) (v t : ℝ) :=
  ∑ n ∈ (spanI v t).filter P, (Dweight f n:ℂ)*G n

def mainIntegral (f : ℤ[X]) (G : ℝ → ℂ) (v t : ℝ) :=
  ∫ x in Set.Icc v t, (evalR f.derivative x:ℂ)*G x

variable {G H : ℝ → ℂ} (hd : ∀ x, HasDerivAt G (H x) x) (hc : Continuous H)

include hd hc in
theorem discrete_parts (f : ℤ[X]) (P : ℤ → Prop) (v t : ℝ) :
    IntegrableOn (fun x => (weightedCount f P v x:ℂ) * H x) (Set.Icc v t) ∧
    (∫ x in Set.Icc v t, (weightedCount f P v x:ℂ) * H x) =
      (weightedCount f P v t:ℂ)*G t - classSum f P G v t := by
  let S := (spanI v t).filter P
  let F := fun n : ℤ => (Set.Ici (n:ℝ)).indicator fun x => (Dweight f n:ℂ)*H x
  have hi : ∀ n ∈ S, IntegrableOn (F n) (Set.Icc v t) :=
    fun _ _ => (continuous_const.mul hc).integrableOn_Icc.indicator measurableSet_Ici
  have he : (fun x => (weightedCount f P v x:ℂ) * H x) =ᵐ[volume.restrict (Set.Icc v t)]
      (fun x => ∑ n ∈ S, F n x) := by
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards with x hx
    have hs : (spanI v x).filter P = S.filter fun n : ℤ => (n:ℝ) ≤ x := by
      ext n
      simp only [S,mem_filter,mem_spanI]
      exact ⟨fun ⟨⟨hv,hu⟩,hp⟩ => ⟨⟨⟨hv,hu.trans hx.2⟩,hp⟩,hu⟩,
        fun ⟨⟨⟨hv,_⟩,hp⟩,hu⟩ => ⟨⟨hv,hu⟩,hp⟩⟩
    rw [weightedCount,hs,Complex.ofReal_sum,sum_mul,sum_filter]
    simp only [F,Dweight,evalR,Set.indicator,Set.mem_Ici]
  refine ⟨(integrable_finsetSum S hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum S hi,weightedCount,Complex.ofReal_sum,
    sum_mul,classSum,← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hv,ht⟩ := mem_spanI.mp (mem_filter.mp hn).1
  have hI : Set.Icc v t ∩ Set.Ici (n:ℝ) = Set.Icc (n:ℝ) t := by
    ext x
    exact ⟨fun ⟨h1,h2⟩ => ⟨h2,h1.2⟩,fun ⟨h1,h2⟩ => ⟨⟨hv.le.trans h1,h2⟩,h1⟩⟩
  unfold F
  rw [setIntegral_indicator measurableSet_Ici,hI,integral_const_mul,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable (n:ℝ) t),mul_sub]
  rfl

include hd hc in
theorem continuous_parts (f : ℤ[X]) {v t : ℝ} (hvt : v ≤ t) :
    (∫ x in Set.Icc v t, ((evalR f x - evalR f v:ℝ):ℂ) * H x) =
      ((evalR f t - evalR f v:ℝ):ℂ) * G t - mainIntegral f G v t := by
  let D := fun x => (evalR f.derivative x:ℂ) * G x
  let A := fun x => ((evalR f x - evalR f v:ℝ):ℂ) * H x
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hD : Continuous D := (Complex.continuous_ofReal.comp (continuous_evalR _)).mul hG
  have hA : Continuous A :=
    (Complex.continuous_ofReal.comp ((continuous_evalR _).sub continuous_const)).mul hc
  have hd' (x : ℝ) : HasDerivAt (fun y => ((evalR f y - evalR f v:ℝ):ℂ) * G y)
      (D x + A x) x :=
    ((f.hasDerivAt_aeval x).sub_const (evalR f v)).ofReal_comp.mul (hd x)
  have he : (∫ x in Set.Icc v t, D x + A x) = ((evalR f t - evalR f v:ℝ):ℂ) * G t := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hvt,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd' x)
        ((hD.add hA).intervalIntegrable v t)]
    simp
  rw [integral_add hD.integrableOn_Icc hA.integrableOn_Icc] at he
  exact eq_sub_of_add_eq' he

include hd hc in
theorem weighted_parts (f : ℤ[X]) (P : ℤ → Prop) {v t B C : ℝ} (hvt : v ≤ t)
    (hbound : ∀ x ∈ Set.Icc v t, |weightedCount f P v x - C*(evalR f x - evalR f v)| ≤ B) :
    ‖classSum f P G v t - (C:ℂ)*mainIntegral f G v t‖ ≤
      B * (‖G t‖ + ∫ x in Set.Icc v t, ‖H x‖) := by
  let M := fun x => (C:ℂ)*(((evalR f x - evalR f v:ℝ):ℂ) * H x)
  let N := fun x => (weightedCount f P v x:ℂ) * H x
  have hm : Continuous M := continuous_const.mul
    ((Complex.continuous_ofReal.comp ((continuous_evalR _).sub continuous_const)).mul hc)
  obtain ⟨hn,hn_int⟩ := discrete_parts hd hc f P v t
  have he : ‖∫ x in Set.Icc v t, N x - M x‖ ≤ B * ∫ x in Set.Icc v t, ‖H x‖ := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (continuous_const.mul hc.norm).integrableOn_Icc
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards with x hx
    dsimp [N,M]
    rw [← mul_assoc,← sub_mul,norm_mul,← Complex.ofReal_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound x hx) (norm_nonneg _)
  rw [integral_sub hn hm.integrableOn_Icc,hn_int] at he
  unfold M at he
  rw [integral_const_mul,continuous_parts hd hc f hvt] at he
  let E := (weightedCount f P v t - C*(evalR f t - evalR f v):ℝ)
  have ht : ‖(E:ℂ)*G t‖ ≤ B*‖G t‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound t ⟨hvt,le_rfl⟩) (norm_nonneg _)
  rw [mul_add]
  apply le_trans _ (add_le_add ht he)
  refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
  unfold E
  push_cast
  ring_nf

end GroupIntersective
