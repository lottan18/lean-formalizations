import FunctionFieldSarkozy.Gauss

/-! The nonprincipal characters in Theorem F. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {n N : ℕ}
  {χ ρ : AddChar K[X] ℂ} {r : K[X]}

/-- (2.2) with the at most n prime-power degrees bounded individually. -/
def Weil (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ r : K[X], r.Monic → ∀ ν : AddChar (U r) ℂ, ν ≠ 1 →
    ‖psi n ν‖ ≤ ((r.natDegree:ℝ)+n) * (Fintype.card K:ℝ)^((n:ℝ)/2)

/-- The principal Gauss sum divided by φ equals μ/φ. -/
def Principal (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ (ρ : AddChar K[X] ℂ) (r : K[X]) (h : Denominator ρ r) [Fintype (AdjoinRoot r)],
    gauss (residueChar h.1 ρ) 1 = (Fintype.card (U r):ℂ) * (muOverPhi r:ℂ)

/-- Lemma 3.5 for the primitive character determined by the fraction. -/
def GaussBound (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ (ρ : AddChar K[X] ℂ) (r : K[X]) (h : Denominator ρ r) [Fintype (AdjoinRoot r)]
    (ν : AddChar (U r) ℂ), ν ≠ 1 →
    ‖gauss (residueChar h.1 ρ) ν‖ ≤ (Fintype.card K:ℝ)^((r.natDegree:ℝ)/2)

theorem good_estimate (w : Weil K) (hp : Principal K) (hg : GaussBound K)
    (h : Denominator ρ r) (hn : 0 < n) :
    ‖(n:ℂ) * (∑ p ∈ unitsAt r n, ρ⁻¹ p) - (muOverPhi r:ℂ) * ((n:ℂ) * (unitsAt r n).card)‖ ≤
      (Fintype.card K:ℝ)^((r.natDegree:ℝ)/2) *
        (((r.natDegree:ℝ)+n) * (Fintype.card K:ℝ)^((n:ℝ)/2)) := by
  let _ := ringFinite h.1
  let F := fun ν : AddChar (U r) ℂ => gauss (residueChar h.1 ρ) ν * psi n ν
  have hs : (∑ ν, if ν = 1 then 0 else F ν) = ∑ ν, F ν - F 1 := by
    have he : F 1 = ∑ ν, if ν = 1 then F ν else 0 := by simp
    conv_rhs => rhs; rw [he]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ν _ => ?_
    by_cases hn : ν = 1 <;> simp [hn]
  have hb (ν : AddChar (U r) ℂ) :
      ‖if ν = 1 then (0:ℂ) else F ν‖ ≤
        (Fintype.card K:ℝ)^((r.natDegree:ℝ)/2) *
          (((r.natDegree:ℝ)+n) * (Fintype.card K:ℝ)^((n:ℝ)/2)) := by
    split
    · rw [norm_zero]; positivity
    next hν =>
      unfold F
      rw [norm_mul]
      exact mul_le_mul (hg ρ r h ν hν) (w n hn r h.1 ν hν) (norm_nonneg _) (by positivity)
  have ht := norm_sum_le_of_le univ (fun ν _ => hb ν)
  rw [hs,sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul] at ht
  unfold F at ht
  rw [decompose h,hp ρ r h,psi_one,mul_assoc (Fintype.card (U r):ℂ) (muOverPhi r:ℂ),
    ← mul_sub,norm_mul,Complex.norm_natCast] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

theorem bad_estimate (hr : r.Monic) (n : ℕ) (ρ : AddChar K[X] ℂ) :
    ‖(n:ℂ) * (∑ p ∈ (irreducibles K n) \ unitsAt r n, ρ⁻¹ p) -
      (muOverPhi r:ℂ) * ((n:ℂ) * ((irreducibles K n) \ unitsAt r n).card)‖ ≤ 2*r.natDegree := by
  let S := (irreducibles K n) \ unitsAt r n
  have hb : (n:ℝ)*S.card ≤ r.natDegree := by exact_mod_cast bad_mass hr n
  have ht : ‖∑ p ∈ S, ρ⁻¹ p‖ ≤ (S.card:ℝ) := by
    simpa using norm_sum_le_of_le S (fun p _ => (polynomial_character_norm ρ⁻¹ p).le)
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  rw [two_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left ht (by positivity)).trans hb)
    ((mul_le_of_le_one_left (by positivity) (muOverPhi_le_one r)).trans hb)

theorem large_case (w : Weil K) (hp : Principal K) (hg : GaussBound K)
    (hn : 0 < n) (hn' : n ≤ N) (ha : Approximation N χ ρ r) (hd : n/2 < r.natDegree) :
    ‖∑ f ∈ level K N n, primeError χ ρ r f‖ ≤
      (Fintype.card K:ℝ)^((r.natDegree:ℝ)/2) *
        (((r.natDegree:ℝ)+n) * (Fintype.card K:ℝ)^((n:ℝ)/2)) +
      2*r.natDegree + (Fintype.card K:ℝ)^(n/2+1) := by
  have hd' := ha.degree
  have he (f : K[X]) (hf : f.natDegree ≤ n) : (ρ*χ) f = 1 := ha.error f (by omega)
  have hη : phase n (ρ*χ) = 1 := by
    rw [phase,if_pos (show trivialOn (n-1) (ρ*χ) from
      fun f hf => he f (by omega)),he (X^n) (by simp)]
  have hh : ∑ p ∈ irreducibles K n, χ p = ∑ p ∈ irreducibles K n, ρ⁻¹ p := by
    refine sum_congr rfl fun p h => ?_
    have ht := he p (mem_filter.mp h).2.le
    rw [AddChar.mul_apply] at ht
    exact eq_inv_of_mul_eq_one_right ht |>.trans (ρ.map_neg_eq_inv p).symm
  have hm : ‖(muOverPhi r:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact muOverPhi_le_one r
  have h1 := good_estimate w hp hg ha.reduced hn
  have h2 := bad_estimate ha.reduced.1 n ρ
  have h3 := (mul_le_mul hm (pnt_complex K hn) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [← norm_mul] at h3
  rw [primeError_eq hn hn',hη,hh,mul_one]
  have hs : unitsAt r n ⊆ irreducibles K n := filter_subset _ _
  have hc : primeCount K n = ((irreducibles K n) \ unitsAt r n).card + (unitsAt r n).card :=
    (card_sdiff_add_card_eq_card hs).symm
  refine le_trans ?_ ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3))
  apply le_of_eq
  congr 1
  rw [← sum_sdiff hs,hc,Nat.cast_add]
  ring

end
end FunctionFieldSarkozy.Paper.Hayes
