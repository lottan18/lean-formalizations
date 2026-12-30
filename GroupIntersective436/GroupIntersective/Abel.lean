import GroupIntersective.SiftedCount
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The two partial summation identities after (A.4).
The discrete identity follows by integrating the indicator of each
terminal subinterval. -/
noncomputable section
open Polynomial MeasureTheory Finset
open scoped Classical
namespace GroupIntersective.Sieve

def partialCount (P : ℤ → Prop) (v t : ℝ) := (((spanI v t).filter P).card:ℝ)

def weightedCount (f : ℤ[X]) (P : ℤ → Prop) (v t : ℝ) :=
  ∑ n ∈ (spanI v t).filter P, aeval (n:ℝ) (derivative f)

def evalR (f : ℤ[X]) (x : ℝ) : ℝ := aeval x f

theorem continuous_evalR (f : ℤ[X]) : Continuous (evalR f) := f.continuous_aeval

theorem derivative_integral (f : ℤ[X]) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Icc a b, evalR (derivative f) x = evalR f b - evalR f a := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => f.hasDerivAt_aeval x)
    ((continuous_evalR _).intervalIntegrable a b)

private theorem count_integrand (P : ℤ → Prop) (v t u : ℝ) (hut : u ≤ t)
    (F : ℝ → ℝ) :
    partialCount P v u * F u =
      ∑ n ∈ (spanI v t).filter P, (Set.Ici (n:ℝ)).indicator F u := by
  have he : (spanI v u).filter P =
      ((spanI v t).filter P).filter fun n : ℤ => (n:ℝ) ≤ u := by
    ext n
    simp only [mem_filter,mem_spanI]
    exact ⟨fun ⟨⟨hv,hu⟩,hp⟩ => ⟨⟨⟨hv,hu.trans hut⟩,hp⟩,hu⟩,
      fun ⟨⟨⟨hv,_⟩,hp⟩,hu⟩ => ⟨⟨hv,hu⟩,hp⟩⟩
  rw [partialCount,he,← nsmul_eq_mul,← sum_const,sum_filter]
  simp [Set.indicator]

theorem discrete_abel (f : ℤ[X]) (P : ℤ → Prop) (v t : ℝ) :
    IntegrableOn (fun x => partialCount P v x * evalR f.derivative.derivative x) (Set.Icc v t) ∧
    (∫ x in Set.Icc v t, partialCount P v x * evalR f.derivative.derivative x) =
      partialCount P v t * evalR f.derivative t - weightedCount f P v t := by
  let F := evalR f.derivative.derivative
  let S := (spanI v t).filter P
  let G := fun n : ℤ => (Set.Ici (n:ℝ)).indicator F
  have hi : ∀ n ∈ S, IntegrableOn (G n) (Set.Icc v t) :=
    fun _ _ => (continuous_evalR _).integrableOn_Icc.indicator measurableSet_Ici
  have he : (fun x => partialCount P v x * F x) =ᵐ[volume.restrict (Set.Icc v t)]
      (fun x => ∑ n ∈ S, G n x) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx =>
      count_integrand P v t x hx.2 F)
  refine ⟨(integrable_finsetSum S hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum S hi,partialCount,← nsmul_eq_mul,
    ← sum_const,weightedCount,← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hv,ht⟩ := mem_spanI.mp (mem_filter.mp hn).1
  have hI : Set.Icc v t ∩ Set.Ici (n:ℝ) = Set.Icc (n:ℝ) t := by
    ext x
    exact ⟨fun ⟨h1,h2⟩ => ⟨h2,h1.2⟩,fun ⟨h1,h2⟩ => ⟨⟨hv.le.trans h1,h2⟩,h1⟩⟩
  unfold G
  rw [setIntegral_indicator measurableSet_Ici,hI]
  exact derivative_integral _ ht

theorem continuous_abel (f : ℤ[X]) {v t : ℝ} (hvt : v ≤ t) :
    (∫ x in Set.Icc v t, (x-v) * evalR f.derivative.derivative x) =
      (t-v) * evalR f.derivative t - (evalR f t - evalR f v) := by
  let H := fun x => (x-v) * evalR f.derivative x - evalR f x
  have hd (x : ℝ) : HasDerivAt H ((x-v) * evalR f.derivative.derivative x) x := by
    have hh := (((hasDerivAt_id' x).sub_const v).mul
      (f.derivative.hasDerivAt_aeval x)).sub (f.hasDerivAt_aeval x)
    simpa only [H,evalR,one_mul,add_sub_cancel_left] using! hh
  have hc : Continuous (fun x => (x-v) * evalR f.derivative.derivative x) :=
    (continuous_id.sub continuous_const).mul (continuous_evalR _)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hvt,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable v t)]
  unfold H
  ring

end GroupIntersective.Sieve
