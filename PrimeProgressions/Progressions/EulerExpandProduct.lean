import Progressions.EulerExpandSupport

/-! Finite Euler product expansion, before introducing the Fourier kernels. -/
open Finset
noncomputable section
namespace Progressions.Selberg
variable {α : Type} [Fintype α] [DecidableEq α] {P : Finset ℕ}

def dirichlet (d : ℕ) (z : ℂ) := (ArithmeticFunction.moebius d : ℂ) * shiftPower d z

lemma shiftPower_prod (S : Finset ℕ) (z : ℂ) :
    (∏ p ∈ S, shiftPower p z) = shiftPower (∏ p ∈ S, p) z := by
  induction S using Finset.induction_on with
  | empty => simp [shiftPower]
  | @insert p S h ih =>
    rw [prod_insert h,prod_insert h,ih]
    simp only [shiftPower,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]

lemma dirichlet_prod (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) (z : ℂ) :
    (∏ p ∈ S, -shiftPower p z) = dirichlet (∏ p ∈ S, p) z := by
  have hm := ArithmeticFunction.isMultiplicative_moebius.map_prod_of_subset_primeFactors
    (∏ p ∈ S, p) S (by rw [Nat.primeFactors_prod hp])
  rw [dirichlet,hm,Int.cast_prod,← shiftPower_prod,← prod_mul_distrib]
  refine prod_congr rfl fun p h => ?_
  simp [ArithmeticFunction.moebius_apply_prime (hp p h)]

lemma selected_prod (hp : ∀ p ∈ P, Nat.Prime p) (f : ↥P → Finset α) (a : α → ℂ) :
    (∏ p : ↥P, ∏ i ∈ f p, -shiftPower p.val (a i)) =
      ∏ i, dirichlet (value f i) (a i) := by
  have he (p : ↥P) : (∏ i ∈ f p, -shiftPower p.val (a i)) =
      ∏ i, if i ∈ f p then -shiftPower p.val (a i) else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [value,← dirichlet_prod _ (fun p h => hp p (selected_subset f i h))]
  unfold selected
  rw [prod_image Subtype.val_injective.injOn,prod_filter]

def allocationTerm (W b : ℕ) (h : α → ℤ) (a c : α → ℂ) (p : ℕ)
    (s : Finset α × Finset α) :=
  ((∏ i ∈ s.1, -shiftPower p (a i)) * (∏ i ∈ s.2, -shiftPower p (c i))) *
    (localDensity W b h p (s.1 ∪ s.2) : ℂ)

def euler (P : Finset ℕ) (W b : ℕ) (h : α → ℤ) (a c : α → ℂ) :=
  ∏ p ∈ P, localFactor W b h p (fun i => shiftPower p (a i)) (fun i => shiftPower p (c i))

def transform (D : α → ℕ × ℕ) (a c : α → ℂ) :=
  ∏ i, dirichlet (D i).1 (a i) * dirichlet (D i).2 (c i)

lemma allocation_product (hp : ∀ p ∈ P, Nat.Prime p) (W b : ℕ) (h : α → ℤ)
    (a c : α → ℂ) (f : Allocation P α) :
    (∏ p : ↥P, allocationTerm W b h a c p.val (f p)) =
      transform (divisors f) a c * (density W b h (divisors f) : ℂ) := by
  rw [density_divisors hp]
  simp only [allocationTerm,prod_mul_distrib,Complex.ofReal_prod,transform,divisors]
  rw [selected_prod hp (fun p => (f p).1),selected_prod hp (fun p => (f p).2)]

theorem euler_eq_sum (hp : ∀ p ∈ P, Nat.Prime p) (W b : ℕ) (h : α → ℤ) (a c : α → ℂ) :
    euler P W b h a c =
      ∑ f : Allocation P α, transform (divisors f) a c * (density W b h (divisors f) : ℂ) := by
  have hl (p : ℕ) :
      localFactor W b h p (fun i => shiftPower p (a i)) (fun i => shiftPower p (c i)) =
      ∑ s, allocationTerm W b h a c p s := by
    rw [Fintype.sum_prod_type]; rfl
  unfold euler
  simp_rw [hl]
  rw [← prod_coe_sort P,Fintype.prod_sum (fun p : ↥P => allocationTerm W b h a c p.val)]
  exact sum_congr rfl fun f _ => allocation_product hp W b h a c f

end Progressions.Selberg
