import FunctionFieldSarkozy.HayesFourier

/-!
A common external input for Pollack's Lemma 5 and (2.2). The hypothesis
is Weil's bound for the inverse roots of the L-functions of nonprincipal
Hayes characters in explicit-formula form. The proper powers are included
in the formula and removed below.
-/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset Real
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {ℓ n : ℕ} {r : K[X]}

abbrev Classes (r : K[X]) (ℓ : ℕ) := U r × Head K ℓ

def label (ℓ : ℕ) (p : unitsAt r n) : Classes r ℓ :=
  (unitOf p.property,leading ℓ (mem_primes.mp (mem_filter.mp (mem_filter.mp p.property).1).1).2.2)

def proper (n : ℕ) := (range n).filter (fun k => 0 < k ∧ k ∣ n ∧ k ≤ n/2)

def powerSum (ν : AddChar (Classes r ℓ) ℂ) (k m : ℕ) :=
  ∑ p : unitsAt r k, (k:ℂ) * (ν (label ℓ p))^m

/-- Weil's inverse-root estimate and the logarithmic-derivative identity
for a character modulo the polynomial r and the first ℓ leading coefficients.
The degree d counts inverse roots with multiplicity. -/
def TraceFormula (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ (r : K[X]), r.Monic → ∀ (ℓ : ℕ) (ν : AddChar (Classes r ℓ) ℂ), ν ≠ 1 →
    ∃ (d : ℕ) (α : Fin d → ℂ), d+1 ≤ ℓ+r.natDegree ∧
      (∀ i, ‖α i‖ ≤ Real.sqrt (Fintype.card K:ℝ)) ∧
      ∀ (n : ℕ), 0 < n →
        powerSum ν n 1 + (∑ k ∈ proper n, powerSum ν k (n/k)) = -∑ i, α i ^ n

theorem unitsAt_subset : unitsAt r n ⊆ irreducibles K n := filter_subset _ _

theorem powerSum_le [Fintype (AdjoinRoot r)] (ν : AddChar (Classes r ℓ) ℂ) (k m : ℕ) :
    ‖powerSum ν k m‖ ≤ (k:ℝ) * primeCount K k := by
  have ht : (unitsAt r k).card ≤ primeCount K k := card_le_card unitsAt_subset
  refine le_trans (norm_sum_le_of_le _ (fun p _ =>
    (show ‖(k:ℂ)*(ν (label ℓ p))^m‖ ≤ (k:ℝ) by
      rw [norm_mul,norm_pow,AddChar.norm_apply,one_pow,mul_one,Complex.norm_natCast]))) ?_
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)

theorem trace_bound (h : TraceFormula K) (hr : r.Monic)
    {ν : AddChar (Classes r ℓ) ℂ} (hν : ν ≠ 1) (hn : 0 < n) :
    ‖powerSum ν n 1‖ ≤ ((ℓ:ℝ)+r.natDegree-1) * (Fintype.card K:ℝ)^((n:ℝ)/2) +
      ∑ k ∈ proper n, (k:ℝ) * primeCount K k := by
  let _ := ringFinite hr
  obtain ⟨d,α,hd,hα,he⟩ := h r hr ℓ ν hν
  have hb (i) : ‖α i^n‖ ≤ (Fintype.card K:ℝ)^((n:ℝ)/2) := by
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hα i) _).trans_eq ?_
    rw [sqrt_eq_rpow,← rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [eq_sub_of_add_eq (he n hn)]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_sum_le_of_le _
    (fun k _ => powerSum_le ν k (n/k))))
  rw [norm_neg]
  refine (norm_sum_le_of_le _ (fun i _ => hb i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [le_sub_iff_add_le]
  exact_mod_cast hd

theorem weil22_of_trace (h : TraceFormula K) : Weil22 K := by
  intro n hn r hr ν hν
  let ν' : AddChar (Classes r 0) ℂ := ν.compAddMonoidHom (AddMonoidHom.fst _ _)
  have hh : ν' ≠ 1 := by
    intro he
    apply hν
    ext x
    exact DFunLike.congr_fun he (x,0)
  have ht := trace_bound h hr hh hn
  simp only [Nat.cast_zero,zero_add,powerSum,pow_one] at ht
  exact ht

theorem proper_bound (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    ∑ k ∈ proper n, (k:ℝ) * primeCount K k ≤
      ((n/2:ℕ):ℝ) * (Fintype.card K:ℝ)^((n:ℝ)/2) := by
  have hq : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  refine (sum_le_sum (g:=fun _ => (Fintype.card K:ℝ)^((n:ℝ)/2)) ?_).trans ?_
  · intro k hk
    obtain ⟨hk,_,hd⟩ := (mem_filter.mp hk).2
    have he : (k:ℝ)*primeCount K k ≤ (Fintype.card K:ℝ)^k := by exact_mod_cast (pnt K k hk).1
    refine he.trans ?_
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le hq
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show k*2 ≤ n by omega)
  have ht : (proper n).card ≤ n/2 := by
    rw [← card_range (n/2)]
    apply card_le_card_of_injOn (fun k : ℕ => k-1)
    · intro k hk
      obtain ⟨h1,_,h2⟩ := (mem_filter.mp hk).2
      exact mem_range.mpr (by dsimp only; omega)
    intro k hk j hj he
    have := (mem_filter.mp hk).2.1
    have := (mem_filter.mp hj).2.1
    dsimp only at he
    omega
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

theorem class_bound (h : TraceFormula K) (hr : r.Monic)
    {ν : AddChar (Classes r ℓ) ℂ} (hν : ν ≠ 1) (hn : 0 < n)
    (hd : ℓ+r.natDegree+n/2 = n) :
    ‖∑ p : unitsAt r n, ν (label ℓ p)‖ ≤ (Fintype.card K:ℝ)^((n:ℝ)/2) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [← Complex.norm_natCast,← norm_mul,mul_sum,Complex.norm_natCast]
  have ht := trace_bound h hr hν hn
  simp only [powerSum,pow_one] at ht
  refine ht.trans ((add_le_add_right (proper_bound K n) _).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he : (ℓ:ℝ)+r.natDegree+((n/2:ℕ):ℝ) = n := by exact_mod_cast hd
  linarith

end
end FunctionFieldSarkozy.Paper.Hayes
