import FunctionFieldSarkozy.LambdaMajor

/-! The cited Hayes–Weil estimate (Theorem F), and the passage from monic
polynomials of one degree to the entire degree box (Corollary 7.1). -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N : ℕ}

def monics (K : Type*) [Field K] [Fintype K] (N : ℕ) := (box K N).filter Monic

def level (K : Type*) [Field K] [Fintype K] (N n : ℕ) :=
  (monics K N).filter (fun f => f.natDegree = n)

def primeError (χ ρ : AddChar K[X] ℂ) (r f : K[X]) : ℂ :=
  (lambdaPrime f:ℂ) * χ f - (muOverPhi r:ℂ) * (ρ*χ) f

/-- The external estimate for monics of fixed positive degree. -/
def TheoremF (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
    ∀ (N n : ℕ), 0 < n → n ≤ N → ∀ (χ ρ : AddChar K[X] ℂ) (r : K[X]),
      Approximation N χ ρ r →
      ‖∑ f ∈ level K N n, primeError χ ρ r f‖ ≤ A * (Fintype.card K:ℝ)^((N:ℝ)*(3/4+ε))

theorem level_zero (K : Type*) [Field K] [Fintype K] (N : ℕ) : level K N 0 = {1} := by
  ext f
  rw [level,mem_filter,monics,mem_filter,mem_box,mem_singleton]
  constructor
  · rintro ⟨⟨_,hm⟩,he⟩
    by_contra hn
    exact (hm.natDegree_pos.mpr hn).ne' he
  · rintro rfl
    simp

theorem sum_degree (F : K[X] → ℂ) (N : ℕ) :
    ∑ f ∈ box K N, F f = F 0 + ∑ a : Kˣ, ∑ n ∈ range (N+1),
      ∑ f ∈ level K N n, F (f*C a.val) := by
  have hl (a : Kˣ) : ∑ n ∈ range (N+1), ∑ f ∈ level K N n, F (f*C a.val) =
      ∑ f ∈ monics K N, F (f*C a.val) := by
    apply sum_fiberwise_of_maps_to
    intro f hf
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_box.mp (mem_filter.mp hf).1))
  simp only [hl]
  rw [← add_sum_erase _ _ (show (0:K[X]) ∈ box K N by simp [mem_box])]
  congr 1
  symm
  rw [← sum_product']
  refine sum_bij (fun af _ => af.2*C af.1.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,f⟩ haf
    obtain ⟨h,hf⟩ := mem_filter.mp (mem_product.mp haf).2
    exact mem_erase.mpr ⟨mul_ne_zero hf.ne_zero (C_ne_zero.mpr a.ne_zero),
      mem_box.mpr ((natDegree_mul_C a.ne_zero).trans_le (mem_box.mp h))⟩
  · rintro ⟨a,f⟩ haf ⟨b,g⟩ hbg he
    have hf : f.Monic := (mem_filter.mp (mem_product.mp haf).2).2
    have hg : g.Monic := (mem_filter.mp (mem_product.mp hbg).2).2
    change f*C a.val = g*C b.val at he
    have hab : a = b := by
      apply Units.ext
      simpa only [leadingCoeff_mul,leadingCoeff_C,hf.leadingCoeff,hg.leadingCoeff,one_mul]
        using congrArg leadingCoeff he
    subst b
    exact Prod.ext rfl (mul_right_cancel₀ (C_ne_zero.mpr a.ne_zero) he)
  · intro f hf
    obtain ⟨hn,hd⟩ := mem_erase.mp hf
    have hne := leadingCoeff_ne_zero.mpr hn
    let a := Units.mk0 f.leadingCoeff hne
    let g := f*C f.leadingCoeff⁻¹
    have hm : g.Monic := by
      unfold g
      rw [Monic,leadingCoeff_mul,leadingCoeff_C,mul_inv_cancel₀ hne]
    have hh : g ∈ box K N := mem_box.mpr
      ((natDegree_mul_C (inv_ne_zero hne)).trans_le (mem_box.mp hd))
    refine ⟨(a,g),mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨hh,hm⟩⟩,?_⟩
    change f*C f.leadingCoeff⁻¹*C f.leadingCoeff = f
    rw [mul_assoc,← map_mul,inv_mul_cancel₀ hne,map_one,mul_one]

omit [Fintype K] in
theorem scale_approximation {χ ρ : AddChar K[X] ℂ} {r : K[X]} (ha : Approximation N χ ρ r)
    (a : Kˣ) : Approximation N (χ.mulShift (C a.val)) (ρ.mulShift (C a.val)) r := by
  refine ⟨⟨ha.reduced.1,?_⟩,ha.degree,?_⟩
  · intro s
    rw [← ha.reduced.2 s]
    constructor
    · intro h f
      have hh := h (C a.val⁻¹*f)
      rwa [AddChar.mulShift_apply,mul_left_comm,← mul_assoc (C a.val),← map_mul,mul_inv_cancel₀ a.ne_zero,
        map_one,one_mul] at hh
    · intro h f
      rw [AddChar.mulShift_apply,mul_left_comm,h]
  · intro f hf
    exact ha.error (C a.val*f) (by rw [natDegree_C_mul a.ne_zero]; exact hf)

theorem primeError_scale (χ ρ : AddChar K[X] ℂ) (r f : K[X]) (a : Kˣ) :
    primeError χ ρ r (f*C a.val) =
      primeError (χ.mulShift (C a.val)) (ρ.mulShift (C a.val)) r f := by
  have hi := (associated_mul_unit_left f _ (isUnit_C.mpr a.isUnit)).irreducible_iff
  simp only [primeError,lambdaPrime,hi,natDegree_mul_C a.ne_zero,AddChar.mul_apply,
    AddChar.mulShift_apply]
  rw [mul_comm f]

end
end FunctionFieldSarkozy.Paper
