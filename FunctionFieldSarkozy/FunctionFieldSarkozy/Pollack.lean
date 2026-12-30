import FunctionFieldSarkozy.TailEstimate
import FunctionFieldSarkozy.PrimeEstimates
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! The monic box in Corollary 3.2 and the first case of Theorem F.
Pollack [15], Lemma 5, is an explicit external input. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {N n : ℕ}
  {χ ρ : AddChar K[X] ℂ} {r : K[X]}

def irreducibles (K : Type*) [Field K] [Fintype K] (n : ℕ) :=
  (primes K n).filter (fun p => p.natDegree = n)

def phase (n : ℕ) (η : AddChar K[X] ℂ) :=
  if trivialOn (n-1) η then η (X^n) else 0

theorem norm_phase (n : ℕ) (η : AddChar K[X] ℂ) : ‖phase n η‖ ≤ 1 := by
  unfold phase
  split
  · exact (polynomial_character_norm _ _).le
  · simp

theorem corollary_3_2 (hn : 0 < n) (hn' : n ≤ N) (η : AddChar K[X] ℂ) :
    ∑ f ∈ level K N n, η f = (Fintype.card K:ℂ)^n * phase n η := by
  have he : level K N n = (box K (n-1)).image (fun f => X^n + f) := by
    ext f
    simp only [level,monics,mem_filter,mem_box,mem_image]
    constructor
    · rintro ⟨⟨_,hm⟩,hd⟩
      obtain ⟨g,hg,h⟩ := (show f.IsMonicOfDegree n from ⟨hd,hm⟩).exists_natDegree_lt hn.ne'
      exact ⟨g,by omega,hg.symm⟩
    · rintro ⟨g,hg,rfl⟩
      have hg' : g.natDegree < n := by omega
      have h : IsMonicOfDegree (X^n+g) n := by
        rw [isMonicOfDegree_iff]
        exact ⟨(natDegree_add_le _ _).trans (by simp [hg'.le]),
          by rw [coeff_add,coeff_X_pow_self,coeff_eq_zero_of_natDegree_lt hg',add_zero]⟩
      exact ⟨⟨h.natDegree_eq.trans_le hn',h.monic⟩,h.natDegree_eq⟩
  rw [he,sum_image (fun _ _ _ _ h => add_left_cancel h)]
  simp only [AddChar.map_add_eq_mul,← mul_sum]
  change η _ * plain (n-1) η = _
  rw [lemma_3_7,phase,Nat.sub_add_cancel hn]
  split <;> simp [mul_comm]

theorem primeError_eq (hn : 0 < n) (hn' : n ≤ N) (χ ρ : AddChar K[X] ℂ) (r : K[X]) :
    ∑ f ∈ level K N n, primeError χ ρ r f =
      (n:ℂ) * (∑ p ∈ irreducibles K n, χ p) -
      (muOverPhi r:ℂ) * ((Fintype.card K:ℂ)^n * phase n (ρ*χ)) := by
  have he : ((level K N n).filter Irreducible) = irreducibles K n := by
    ext p
    simp only [level,monics,mem_filter,mem_box,irreducibles,mem_primes]
    exact ⟨fun h => ⟨⟨h.1.2.le,h.2,h.1.1.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.2.trans_le hn',h.1.2.2⟩,h.2⟩,h.1.2.1⟩⟩
  unfold primeError
  rw [sum_sub_distrib,← mul_sum,corollary_3_2 hn hn',← he,mul_sum,sum_filter]
  congr 1
  refine sum_congr rfl fun f hf => ?_
  simp only [lambdaPrime,(mem_filter.mp hf).2]
  split <;> simp

/-- Lemma 5 of Pollack. Its two alternatives are encoded by phase. -/
def Pollack (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (χ ρ : AddChar K[X] ℂ) (r : K[X]), Approximation n χ ρ r →
    ‖(∑ p ∈ irreducibles K n, χ p) -
      (muOverPhi r:ℂ) * (phase n (ρ*χ) * primeCount K n)‖ ≤
        (Fintype.card K:ℝ)^((n:ℝ)-((n/2:ℕ):ℝ)/2)

theorem pnt_complex (K : Type*) [Field K] [Fintype K] (hn : 0 < n) :
    ‖(n:ℂ)*primeCount K n - (Fintype.card K:ℂ)^n‖ ≤
      (Fintype.card K:ℝ)^(n/2+1) := by
  obtain ⟨h1,h2⟩ := pnt K n hn
  rw [← Nat.cast_mul,← Nat.cast_pow,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos
      (sub_nonpos.mpr (by exact_mod_cast h1)),neg_sub,sub_le_iff_le_add',← Nat.cast_pow]
  exact_mod_cast h2

theorem small_case (h : Pollack K) (hn : 0 < n) (hn' : n ≤ N)
    (ha : Approximation N χ ρ r) (hd : r.natDegree ≤ n/2) :
    ‖∑ f ∈ level K N n, primeError χ ρ r f‖ ≤
      (n:ℝ) * (Fintype.card K:ℝ)^((n:ℝ)-((n/2:ℕ):ℝ)/2) +
      (Fintype.card K:ℝ)^(n/2+1) := by
  have he := h n hn χ ρ r ⟨ha.reduced,hd,fun f hf => ha.error f (by omega)⟩
  have hm : ‖(muOverPhi r:ℂ) * phase n (ρ*χ)‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa using mul_le_mul (muOverPhi_le_one r) (norm_phase n (ρ*χ)) (norm_nonneg _) zero_le_one
  rw [primeError_eq hn hn']
  have h1 := mul_le_mul (le_of_eq (Complex.norm_natCast n)) he (norm_nonneg _) (by positivity)
  have h2 := (mul_le_mul hm (pnt_complex K hn) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [← norm_mul] at h1 h2
  refine le_trans ?_ ((norm_add_le _ _).trans (add_le_add h1 h2))
  exact le_of_eq (congrArg norm (by ring))

end
end FunctionFieldSarkozy.Paper.Hayes
