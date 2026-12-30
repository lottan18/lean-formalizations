import Progressions.Moments
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Theorem D. The class of tests is allowed to be infinite.
Using the closed unit cube for the model yields the unit cap. -/
open Finset Polynomial
noncomputable section
namespace Progressions.Model
variable {d N : ℕ} [NeZero N]

theorem mass_add (f g : Box d N → ℝ) :
    mass (fun x => f x + g x) = mass f + mass g := by
  simp [mass,sum_add_distrib,add_div]

theorem mean_upper {F : Set (Box d N → ℝ)} {nu : Box d N → ℝ} {K : ℕ} {η : ℝ}
    (ho : Orthogonal nu F K η) (he : η ≤ 1) : mass nu ≤ 2 := by
  have h := ho 0 (Nat.zero_le K) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  simp only [bias,corr,Finset.univ_eq_empty,prod_empty,mul_one,mass_sub,mass_const] at h
  linarith [(abs_le.mp h).2]

theorem pointwise (a b x t ε : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) (_he : 0 < ε)
    (ht : |t - max x 0| ≤ ε/8) :
    (a - (if 0 < x then 1 else 0)) * x ≤ (b-1)*t + ε/8*(b+1) := by
  have h1 : (a - (if 0 < x then 1 else 0)) * x ≤ (b-1)*max x 0 := by
    split
    · next hx =>
      rw [max_eq_left hx.le]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right hb _) hx.le
    · next hx =>
      rw [max_eq_right (le_of_not_gt hx),mul_zero,sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hx)
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 (ha.trans hb)
  linarith [(abs_le.mp ht).2]

theorem against_separator {f nu φ : Box d N → ℝ} {ε : ℝ} (he : 0 < ε)
    (hf : Bounded f nu) (hφ : ∀ x, |φ x| ≤ 1) (hn : mass nu ≤ 2)
    (p : Polynomial ℝ) (hp : ∀ t ∈ Set.Icc (-1:ℝ) 1, |p.eval t - max t 0| < ε/8)
    (hpoly : |bias nu (fun x => p.eval (φ x))| ≤ ε/4) :
    ∃ g, Bounded g (fun _ => 1) ∧ corr f g φ ≤ ε := by
  let g (x) : ℝ := if 0 < φ x then 1 else 0
  refine ⟨g,fun x => by unfold g; split <;> simp,?_⟩
  have h := mass_mono (fun x => pointwise (f x) (nu x) (φ x) (p.eval (φ x)) ε
    (hf x).1 (hf x).2 he (hp _ (abs_le.mp (hφ x))).le)
  rw [mass_add,mass_smul,mass_add,mass_const] at h
  apply h.trans
  change bias nu (fun x => p.eval (φ x)) + ε/8 * (mass nu + 1) ≤ ε
  nlinarith [(abs_le.mp hpoly).2]

/-- The order K and tolerance η depend only on ε. In particular, they are
independent of N, the number of tests and the dimension of the ambient box. -/
theorem theorem_D {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ d N : ℕ, ∀ [NeZero N], ∀ F : Set (Box d N → ℝ), (∀ u ∈ F, ∀ x, |u x| ≤ 1) →
      ∀ nu : Box d N → ℝ, Orthogonal nu F K η →
      ∀ f, Bounded f nu → TestModel f F ε := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun x => max x 0) (by fun_prop) (ε/8) (by positivity)
  let η := min 1 (ε/4/(cost p + 1))
  have hc : 0 ≤ cost p := sum_nonneg fun _ _ => abs_nonneg _
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hcost : cost p * η ≤ ε/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < cost p + 1)).mp
      (show η ≤ ε/4/(cost p + 1) from min_le_right _ _)
    linarith
  refine ⟨p.natDegree,η,hη,?_⟩
  intro d N hN F hF nu ho f hf
  by_contra hn
  obtain ⟨ι,hι,U,c,hu,hc',hs⟩ := separator he hn
  have hu' := combination_bound hF hu hc'
  have hb := (polynomial_bias p ho hu hc').trans hcost
  obtain ⟨g,hg,h⟩ := against_separator he hf hu' (mean_upper ho (min_le_left _ _)) p hp hb
  exact (hs g hg).not_ge h

end Progressions.Model
