import FunctionFieldSarkozy.Controlled

/-! The end of §6. The two Ramanujan coefficients and their shifts. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {R N : ℕ}

def localBound (b : ℝ → ℝ) : Prop := ∀ q : ℝ, 2 ≤ q → |b q| * q ≤ 4

theorem lambda_local_bound : localBound aLambda := by
  intro q hq
  rw [aLambda,abs_div,abs_neg,abs_one,abs_of_pos (by linarith),div_mul_eq_mul_div,
    div_le_iff₀ (by linarith)]
  linarith

theorem h_local_bound : localBound aH := by
  intro q hq
  have hh : 0 < q := by linarith
  rw [aH,abs_of_pos (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
  linarith

theorem alpha_product (b : ℝ → ℝ) (v : LocalTuple K R) (hd : (modulus v).natDegree ≤ R) :
    alpha b v = ∏ p ∈ factors (modulus v), b (size p) := by
  rw [alpha,if_pos hd,factors,prod_filter]
  let g := fun p : K[X] => if p ∣ modulus v then b (size p) else 1
  have he : ∏ p ∈ primes K (modulus v).natDegree, g p = ∏ p ∈ primes K R, g p := by
    apply prod_subset (primes_mono hd)
    intro p hp hn
    exact if_neg (fun h => hn (mem_primes.mpr
      ⟨natDegree_le_of_dvd h (modulus_monic v).ne_zero,(mem_primes.mp hp).2⟩))
  refine Eq.trans ?_ he.symm
  rw [← prod_attach (primes K R) g]
  apply prod_congr rfl
  intro p _
  unfold g
  rw [active_iff v p,res_card,Nat.cast_pow,size]
  by_cases h : v p = 1 <;> simp [h]

theorem alpha_bound {b : ℝ → ℝ} (h : localBound b) (v : LocalTuple K R)
    (hd : (modulus v).natDegree ≤ R) :
    |alpha b v| * size (modulus v) ≤ ((2:ℝ)^(factors (modulus v)).card)^2 := by
  have hs := (primorial_squarefree K R).squarefree_of_dvd (modulus_dvd_primorial v)
  let s := modulus v
  have he : size s = ∏ p ∈ factors s, size p := by
    simp only [size,prod_pow_eq_pow_sum,factors_mass (modulus_monic v) hs,s]
  rw [alpha_product b v hd,abs_prod,he,← prod_mul_distrib]
  calc
    _ ≤ ∏ _p ∈ factors s, (4:ℝ) := by
      first | apply prod_le_prod (fun p _ => mul_nonneg (abs_nonneg _) (size_pos _).le) | apply prod_le_prod₀ (fun p _ => mul_nonneg (abs_nonneg _) (size_pos _).le)
      intro p hp
      apply h
      unfold size
      exact_mod_cast (show 2 ≤ (Fintype.card K)^p.natDegree from
        Nat.one_lt_pow (mem_primes.mp (mem_filter.mp hp).1).2.1.natDegree_pos.ne' Fintype.one_lt_card)
    _ = _ := by rw [prod_const,← pow_mul,mul_comm,pow_mul]; norm_num [s]

namespace Series

def ramanujan (b : ℝ → ℝ) (R : ℕ) (y : K[X]) : Series K where
  supp := (univ.filter fun v : LocalTuple K R => (modulus v).natDegree ≤ R).image combined
  c := fun χ => ∑ v : LocalTuple K R, if combined v = χ then (alpha b v:ℂ)*χ y else 0

theorem ramanujan_c (b : ℝ → ℝ) (y : K[X]) (v : LocalTuple K R) :
    (ramanujan b R y).c (combined v) = (alpha b v:ℂ) * combined v y := by
  simp only [ramanujan,combined_injective.eq_iff,Fintype.sum_ite_eq']

theorem ramanujan_represents (b : ℝ → ℝ) (R : ℕ) (y : K[X]) :
    (ramanujan b R y).Represents (fun f => truncated b R (f+y)) := by
  intro f
  rw [truncated_expansion]
  change _ = ∑ χ ∈ (univ.filter fun v : LocalTuple K R => (modulus v).natDegree ≤ R).image combined,
    (ramanujan b R y).c χ * χ f
  rw [sum_image combined_injective.injOn,sum_filter]
  refine sum_congr rfl ?_
  intro v _
  split
  · rw [ramanujan_c,AddChar.map_add_eq_mul]; ring
  next hv => simp [alpha,hv]

theorem ramanujan_controlled {b : ℝ → ℝ} (hb : localBound b) (y : K[X]) (hn : R ≤ N)
    {D : ℝ} (hD : DivisorLimit K N D) :
    (ramanujan b R y).Controlled R (D^2) := by
  intro χ h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  have he : denom (combined v) = modulus v := denom_eq (denominator_combined v)
  have hd := (mem_filter.mp hv).2
  have hs := (primorial_squarefree K R).squarefree_of_dvd (modulus_dvd_primorial v)
  constructor
  · exact ⟨by rw [he]; exact modulus_monic v,by rw [he]; exact hs,by rw [he]; exact hd⟩
  rw [ramanujan_c,he,norm_mul,polynomial_character_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (alpha_bound hb v hd).trans (pow_le_pow_left₀ (by positivity)
    (hD _ (modulus_monic v) hs (hd.trans hn)) _)

theorem ramanujan_sparse {b : ℝ → ℝ} (hb : localBound b) (y : K[X]) (X : ℕ → ℕ)
    (hn : ∀ n, X n ≤ n) : Sparse (fun n => ramanujan b (X n) y) X := by
  intro ε hε
  filter_upwards [divisor_limit K (half_pos hε)] with N hd
  have h := ramanujan_controlled hb y (hn N) hd
  rwa [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ Fintype.card K),Nat.cast_ofNat,
    show (N:ℝ)*(ε/2)*2 = N*ε by ring] at h

end Series
end
end FunctionFieldSarkozy.Paper
