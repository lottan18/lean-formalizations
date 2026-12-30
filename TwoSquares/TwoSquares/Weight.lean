import TwoSquares.Approximation
import Mathlib.Topology.Instances.AddCircle.Defs

/-! # Identification with the weight in equation (3)

We sum over the full integer lattice with coordinates ((x,y),v).
Absolute convergence justifies separating v before evaluating the
real part. The factor at v = 0 has half weight. -/
noncomputable section
namespace TwoSquares
open Real Finset Filter Poisson.Gaussian

def weightTerm (U : ℝ → ℝ) (H θ : ℝ) (z : (ℤ × ℤ) × ℤ) : ℂ :=
  ((U (z.1.1/H) * U (z.1.2/H) : ℝ) : ℂ) *
    kernel H (θ * ((z.1.1:ℝ)^2 + (z.1.2:ℝ)^2)) z.2

/-- Expansion of the complex summand with the Gaussian and the phase
written separately. -/
theorem weightTerm_eq (U : ℝ → ℝ) (H θ : ℝ) (x y v : ℤ) :
    weightTerm U H θ ((x,y),v) =
      ((U (x/H) * U (y/H) * Real.exp (-(v:ℝ)^2/H^2) : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * θ * (v:ℂ)^2 * ((x:ℂ)^2 + (y:ℂ)^2)) := by
  unfold weightTerm kernel
  dsimp
  push_cast
  rw [mul_assoc ((U _ : ℂ) * (U _ : ℂ))]
  rw [show 2 * (π:ℂ) * Complex.I * ((θ:ℂ) * ((x:ℂ)^2 + (y:ℂ)^2)) * (v:ℂ)^2 =
      2 * π * Complex.I * θ * (v:ℂ)^2 * ((x:ℂ)^2 + (y:ℂ)^2) by ring]

def paperB (U : ℝ → ℝ) (H θ : ℝ) : ℂ :=
  ((1/2 : ℝ) : ℂ) * ∑' z : (ℤ × ℤ) × ℤ, weightTerm U H θ z

def paperF (U : ℝ → ℝ) (H θ : ℝ) : ℂ := paperB U H θ / paperB U H 0

namespace Profile
variable (u : Profile)
theorem compactSupport : HasCompactSupport u.U :=
  HasCompactSupport.intro isCompact_Icc fun t ht ↦ by
    by_contra h
    exact ht (u.support t h)


variable {H : ℝ}

private def intPair (p : ℕ × ℕ) : ℤ × ℤ := (p.1,p.2)

private def spatialGrid (H : ℝ) : Finset (ℤ × ℤ) :=
  (grid H ×ˢ grid H).image intPair

private theorem outside_grid (hh : 0 < H) {p : ℤ × ℤ} (hp : p ∉ spatialGrid H)
    (θ : ℝ) (v : ℤ) : weightTerm u.U H θ (p,v) = 0 := by
  have hmem (x : ℤ) (hx : u.U (x/H) ≠ 0) :
      x.toNat ∈ grid H ∧ (x.toNat:ℤ) = x := by
    obtain ⟨hl,hr⟩ := u.support _ hx
    have hx0 : 0 < x := by
      have h : H ≤ (x:ℝ) := by simpa using (le_div_iff₀ hh).mp hl
      exact_mod_cast hh.trans_le h
    have he := Int.toNat_of_nonneg hx0.le
    refine ⟨mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩,he⟩
    rw [← Int.cast_natCast,he]
    exact (div_le_iff₀ hh).mp hr
  by_cases hx : u.U (p.1/H) = 0
  · simp [weightTerm,hx]
  by_cases hy : u.U (p.2/H) = 0
  · simp [weightTerm,hy]
  obtain ⟨hx',he⟩ := hmem p.1 hx
  obtain ⟨hy',hf⟩ := hmem p.2 hy
  exact (hp (mem_image.mpr ⟨(p.1.toNat,p.2.toNat),mem_product.mpr ⟨hx',hy'⟩,
    Prod.ext he hf⟩)).elim

private theorem sum_kernel (hh : 0 < H) (η : ℝ) :
    Summable (fun v : ℤ => kernel H η v) := by
  simp_rw [kernel_eq]
  simpa only [Complex.ofReal_intCast] using
    Poisson.GaussianExpansion.integer_gaussian_summable (coefficient_re_pos hh η)

theorem weightTerm_summable (hh : 0 < H) (θ : ℝ) : Summable (weightTerm u.U H θ) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · intro p
    exact ((sum_kernel hh (θ * ((p.1:ℝ)^2 + (p.2:ℝ)^2))).mul_left
      ((u.U (p.1/H) * u.U (p.2/H) : ℝ) : ℂ)).norm
  · apply summable_of_ne_finset_zero (s:=spatialGrid H)
    intro p hp
    simp only [u.outside_grid hh hp,norm_zero,tsum_zero]

theorem paperB_sampling (hh : 0 < H) (θ : ℝ) :
    paperB u.U H θ = ((1/2 : ℝ) : ℂ) *
      ∑ p ∈ grid H ×ˢ grid H,
        ((u.sample H p.1 * u.sample H p.2 : ℝ) : ℂ) *
          ∑' v : ℤ, kernel H (θ*normForm p) v := by
  have hi : Function.Injective intPair := by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simpa [intPair] using h
  rw [paperB,(u.weightTerm_summable hh θ).tsum_prod]
  rw [tsum_eq_sum (s:=spatialGrid H) (fun p hp => by simp only [u.outside_grid hh hp,tsum_zero])]
  rw [spatialGrid,sum_image hi.injOn]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [← (sum_kernel hh (θ*normForm p)).tsum_mul_left]
  apply tsum_congr
  intro v
  simp only [weightTerm,intPair,Int.cast_natCast,sample,normForm,Nat.cast_add,Nat.cast_pow]

theorem paperB_re (hh : 0 < H) (θ : ℝ) : (paperB u.U H θ).re = u.B H θ := by
  rw [u.paperB_sampling hh,Complex.re_ofReal_mul,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [Complex.re_ofReal_mul,MajorArc.kernel_tsum hh]
  ring_nf

theorem paperB_zero (hh : 0 < H) : paperB u.U H 0 = (u.B H 0 : ℂ) := by
  apply Complex.ext
  · exact u.paperB_re hh 0
  · rw [paperB,Complex.im_ofReal_mul,Complex.im_tsum (u.weightTerm_summable hh 0)]
    simp only [weightTerm,kernel,zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
      mul_one,Complex.im_ofReal_mul,Complex.ofReal_im,tsum_zero]

theorem paperF_re (hh : 0 < H) (θ : ℝ) : (paperF u.U H θ).re = u.F H θ := by
  rw [paperF,u.paperB_zero hh,Complex.div_ofReal_re,u.paperB_re hh,F]

end Profile

open scoped ContDiff

/-- The profile hypotheses of Section 3. The support in the paper is the
closed support, and nonnegativity is fixed before equation (3). -/
def smoothProfile (U : ℝ → ℝ) (hs : ContDiff ℝ ∞ U) (hn : ∀ x, 0 ≤ U x)
    (ht : tsupport U = Set.Icc 1 2) : Profile where
  U := U
  cont := hs.continuous
  nonneg := hn
  support x hx := ht ▸ subset_tsupport U (show x ∈ Function.support U from hx)
  positive := by
    by_contra! h
    have hz : U = 0 := funext fun x => (h x).antisymm (hn x)
    have he := (tsupport_eq_empty_iff.mpr hz).symm.trans ht
    exact (Set.nonempty_Icc.mpr (by norm_num : (1:ℝ) ≤ 2)).ne_empty he.symm


theorem paperF_periodic (U : ℝ → ℝ) (H : ℝ) : Function.Periodic (paperF U H) 1 := by
  intro θ
  unfold paperF
  apply congrArg (· / paperB U H 0)
  unfold paperB
  apply congrArg (_ * ·)
  apply tsum_congr
  rintro ⟨⟨x,y⟩,v⟩
  rw [weightTerm_eq,weightTerm_eq]
  have he : 2 * (π:ℂ) * Complex.I * ((θ+1:ℝ):ℂ) * (v:ℂ)^2 * ((x:ℂ)^2+(y:ℂ)^2) =
      2 * (π:ℂ) * Complex.I * θ * (v:ℂ)^2 * ((x:ℂ)^2+(y:ℂ)^2) +
      ((v^2*(x^2+y^2):ℤ):ℂ) * (2 * (π:ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

end TwoSquares
