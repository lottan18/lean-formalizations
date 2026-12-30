import FunctionFieldSarkozy.TraceFormula

/-!
Pollack's Lemma 5 from the explicit formula for Hayes characters. Separate
the residue and leading-coefficient components of the phase. The first
has mean μ/φ and the second has mean given by Corollary 3.2.
-/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset Real
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {ℓ n : ℕ} {r : K[X]}
  {χ ρ : AddChar K[X] ℂ}

theorem all_units (hr : r.Monic) (hd : r.natDegree < n) :
    unitsAt r n = irreducibles K n := by
  refine Subset.antisymm unitsAt_subset ?_
  intro p hp
  refine mem_filter.mpr ⟨hp,?_⟩
  by_contra h
  obtain ⟨hi,hp'⟩ := mem_filter.mp hp
  have hh := natDegree_le_of_dvd (nonunit_dvd (mem_primes.mp hi).2.1 h) hr.ne_zero
  omega

def classPhase (h : Denominator ρ r) (χ : AddChar K[X] ℂ) (n : ℕ) (u : Classes r ℓ) :=
  residueChar h.1 ρ u.1.toMul.val * headPhase n (ρ*χ) u.2

theorem classPhase_norm [Fintype (AdjoinRoot r)]
    (h : Denominator ρ r) (χ : AddChar K[X] ℂ) (n : ℕ) (u : Classes r ℓ) :
    ‖classPhase h χ n u‖ = 1 := by
  rw [classPhase,norm_mul,AddChar.norm_apply,headPhase_norm,one_mul]

theorem classPhase_sum [Fintype (AdjoinRoot r)] (ha : Approximation n χ ρ r) (hn : 0 < n)
    (hd : ℓ+r.natDegree+n/2 = n) :
    ∑ u : Classes r ℓ, classPhase ha.reduced χ n u =
      (Fintype.card (Classes r ℓ):ℂ) * ((muOverPhi r:ℂ)*phase n (ρ*χ)) := by
  have he (f : K[X]) (hf : f.natDegree < n-ℓ) : (ρ*χ) f = 1 := ha.error f (by omega)
  have hp : ∑ u : U r, residueChar ha.reduced.1 ρ u.toMul.val =
      (Fintype.card (U r):ℂ)*(muOverPhi r:ℂ) := by
    simpa only [gauss,AddChar.one_apply,mul_one] using
      principal K ρ r ha.reduced
  rw [Fintype.sum_prod_type]
  simp only [classPhase,← mul_sum,headPhase_sum hn (by omega : ℓ ≤ n) he,← sum_mul,hp,
    Classes,Fintype.card_prod,Nat.cast_mul]
  ring

theorem phase_labels (ha : Approximation n χ ρ r) (hn : 0 < n)
    (hd : ℓ+r.natDegree+n/2 = n) :
    ∑ p : unitsAt r n, classPhase ha.reduced χ n (label ℓ p) =
      ∑ p ∈ irreducibles K n, χ p := by
  have he (f : K[X]) (hf : f.natDegree < n-ℓ) : (ρ*χ) f = 1 := ha.error f (by omega)
  have hs := all_units ha.reduced.1 (n:=n) (by have := ha.degree; omega)
  rw [← hs,← sum_attach _ (fun p => χ p)]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨hp,hp'⟩ := mem_filter.mp (unitsAt_subset p.property)
  have hm := (mem_primes.mp hp).2.2
  change residueChar ha.reduced.1 ρ (AdjoinRoot.mk r p.val) *
    headPhase n (ρ*χ) (leading ℓ hm) = χ p.val
  rw [residueChar_mk ha.reduced,headPhase_leading hn (by omega) he hm hp',
    ← AddChar.mul_apply,inv_mul_cancel_left]

theorem classes_card_le [Fintype (AdjoinRoot r)] (hr : r.Monic) (ℓ : ℕ) :
    Fintype.card (Classes r ℓ) ≤ Fintype.card K ^ (ℓ+r.natDegree) := by
  have hc : Fintype.card (AdjoinRoot r) = Fintype.card K ^ r.natDegree := by
    rw [Module.card_eq_pow_finrank (K:=K),
      (AdjoinRoot.powerBasis hr.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  have hu : Fintype.card (U r) ≤ Fintype.card (AdjoinRoot r) :=
    Fintype.card_le_of_injective (fun u : U r => u.toMul.val)
      (fun _ _ he => Additive.toMul.injective (Units.ext he))
  rw [Fintype.card_prod,head_card,pow_add,mul_comm]
  exact Nat.mul_le_mul_left _ (hu.trans_eq hc)

theorem size_bound [Fintype (AdjoinRoot r)] (hr : r.Monic)
    (hd : ℓ+r.natDegree+n/2 = n) :
    Real.sqrt (Fintype.card (Classes r ℓ):ℝ) * (Fintype.card K:ℝ)^((n:ℝ)/2) ≤
      (Fintype.card K:ℝ)^((n:ℝ)-((n/2:ℕ):ℝ)/2) := by
  have hh : (Fintype.card (Classes r ℓ):ℝ) ≤ (Fintype.card K:ℝ)^(ℓ+r.natDegree) :=
    by exact_mod_cast classes_card_le hr ℓ
  refine (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hh) (by positivity)).trans_eq ?_
  rw [sqrt_eq_rpow,← rpow_natCast,← rpow_mul (by positivity),← rpow_add (by positivity)]
  congr 1
  have he : ((ℓ+r.natDegree:ℕ):ℝ) + ((n/2:ℕ):ℝ) = n := by exact_mod_cast hd
  linarith

theorem pollack_of_trace (h : TraceFormula K) : Pollack K := by
  intro n hn χ ρ r ha
  let _ := ringFinite ha.reduced.1
  let ℓ := n - n/2 - r.natDegree
  have hd : ℓ+r.natDegree+n/2 = n := by unfold ℓ; have := ha.degree; omega
  have ht := fourier_transfer (classPhase ha.reduced χ n) (classPhase_norm _ _ _) (label ℓ)
    (classPhase_sum ha hn hd) (by positivity : (0:ℝ) ≤ (Fintype.card K:ℝ)^((n:ℝ)/2))
    (fun ν hν => class_bound h ha.reduced.1 hν hn hd)
  rw [phase_labels ha hn hd,Fintype.card_coe,all_units ha.reduced.1 (by have := ha.degree; omega),
    mul_assoc] at ht
  exact ht.trans (size_bound ha.reduced.1 hd)

theorem theorem_F_of_trace (h : TraceFormula K) : TheoremF K :=
  theorem_F_of_pollack_and_weil (pollack_of_trace h) (weil22_of_trace h)

end
end FunctionFieldSarkozy.Paper.Hayes

namespace FunctionFieldSarkozy
open Polynomial Finset Filter Real Paper
variable {K : Type*} [Field K] [Fintype K]

theorem theorem_1_upper_D_of_trace (h : ringChar K ≠ 2) (t : Hayes.TraceFormula K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (D K N:ℝ) ≤ C * (Fintype.card K : ℝ)^(((N:ℝ)+1)*(11/12+ε)) :=
  theorem_1_upper_D h (Hayes.pollack_of_trace t) (Hayes.weil22_of_trace t) hε

end FunctionFieldSarkozy
