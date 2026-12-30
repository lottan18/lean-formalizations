import FunctionFieldSarkozy.Beta
import FunctionFieldSarkozy.VanDerCorput

/-! The truncated Ramanujan expansions of §4 and the proxy of §5.

For the squarefree modulus, use its nontrivial residue characters prime
by prime. Their product is the frequency. Only the primes with a nontrivial
character contribute to the degree and to the coefficient. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {R Q : ℕ}

def modulus (v : LocalTuple K R) : K[X] :=
  ∏ p, if v p = 1 then 1 else p.val

theorem modulus_monic (v : LocalTuple K R) : (modulus v).Monic := by
  apply monic_prod_of_monic
  intro p _
  split
  · exact monic_one
  · exact (mem_primes.mp p.property).2.2

theorem combined_modulus (v : LocalTuple K R) (f : K[X]) : combined v (modulus v * f) = 1 := by
  rw [combined,AddChar.prod_apply]
  apply prod_eq_one
  intro p _
  by_cases h : v p = 1
  · simp [h]
  have hd : p.val ∣ modulus v := by
    have hp := dvd_prod_of_mem (fun p => if v p = 1 then (1:K[X]) else p.val) (mem_univ p)
    rw [if_neg h] at hp
    exact hp
  change v p (AdjoinRoot.mk p.val (modulus v * f)) = 1
  rw [AdjoinRoot.mk_eq_zero.mpr (dvd_mul_of_dvd_left hd _),AddChar.map_zero_eq_one]

def alpha (b : ℝ → ℝ) (v : LocalTuple K R) : ℝ :=
  if (modulus v).natDegree ≤ R then
    ∏ p, if v p = 1 then 1 else b (Fintype.card (Res p)) else 0

def aLambda (q : ℝ) := -1/(q-1)
def aH (q : ℝ) := 3/(q+3)

def truncated (b : ℝ → ℝ) (R : ℕ) (f : K[X]) : ℝ :=
  (∑ v : LocalTuple K R, (alpha b v:ℂ) * combined v f).re

theorem truncated_expansion (b : ℝ → ℝ) (R : ℕ) (f : K[X]) :
    (truncated b R f:ℂ) = ∑ v : LocalTuple K R, (alpha b v:ℂ) * combined v f := by
  apply Complex.conj_eq_iff_re.mp
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ ?_
  intro v
  have ha : alpha b v⁻¹ = alpha b v := by
    have hm : modulus v⁻¹ = modulus v := by
      apply prod_congr rfl
      intro p _
      by_cases hp : v p = 1 <;> simp [hp]
    rw [alpha,alpha,hm]
    split
    · apply prod_congr rfl
      intro p _
      by_cases hp : v p = 1 <;> simp [hp]
    · rfl
  have hh : conj (combined v f) = combined v⁻¹ f := by
    simp only [combined,AddChar.prod_apply, map_prod, AddChar.compAddMonoidHom_apply,
      Pi.inv_apply,AddChar.inv_apply,AddChar.map_neg_eq_conj]
  rw [map_mul,Complex.conj_ofReal,hh,Equiv.inv_apply,ha]

def lambdaPrime (f : K[X]) : ℝ := if Irreducible f then f.natDegree else 0

def weight (N : ℕ) (f : K[X]) : ℝ :=
  lambdaPrime (f+1) * truncated aLambda (N/12) (f-1) * truncated aH (N/12) f

theorem weight_support (N : ℕ) : Supported (weight (K:=K) N) := by
  intro f hf
  by_contra h
  exact hf (by simp [weight,lambdaPrime,h])

def proxy (N : ℕ) (f : K[X]) : ℝ :=
  truncated aLambda (N/4) (f+1) * truncated aLambda (N/12) (f-1) * truncated aH (N/12) f

abbrev Triple (K : Type*) [Field K] [Fintype K] (R Q : ℕ) :=
  LocalTuple K R × LocalTuple K Q × LocalTuple K Q

def freq (v : Triple K R Q) := combined v.1 * combined v.2.1 * combined v.2.2

def coeff (v : Triple K R Q) : ℂ :=
  (alpha aLambda v.1:ℂ) * combined v.1 1 *
    ((alpha aLambda v.2.1:ℂ) * combined v.2.1 (-1)) * (alpha aH v.2.2:ℂ)

def betaTrunc (N : ℕ) (χ : AddChar K[X] ℂ) : ℂ :=
  ∑ v : Triple K (N/4) (N/12), if freq v = χ then coeff v else 0

theorem proxy_expansion (N : ℕ) (f : K[X]) :
    (proxy N f:ℂ) = ∑ v : Triple K (N/4) (N/12), coeff v * freq v f := by
  rw [proxy,Complex.ofReal_mul,Complex.ofReal_mul,truncated_expansion,truncated_expansion,
    truncated_expansion,Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro z _
  simp only [coeff,freq,AddChar.mul_apply,sub_eq_add_neg,AddChar.map_add_eq_mul]
  ring

/-- The denominator condition, in terms of a character trivial on the principal ideal. -/
def Small (D : ℕ) (χ : AddChar K[X] ℂ) : Prop :=
  ∃ r : K[X], r ≠ 0 ∧ r.natDegree ≤ D ∧ ∀ f, χ (r * f) = 1

omit [Fintype K] in
theorem small_one (D : ℕ) : Small D (1 : AddChar K[X] ℂ) :=
  ⟨1,one_ne_zero,by simp,by simp⟩

omit [Fintype K] in
theorem small_mul {U V : ℕ} {χ θ : AddChar K[X] ℂ} (h : Small U χ) (k : Small V θ) :
    Small (U+V) (χ*θ) := by
  obtain ⟨r,hr,hu,hχ⟩ := h
  obtain ⟨s,hs,hv,hθ⟩ := k
  refine ⟨r*s,mul_ne_zero hr hs,natDegree_mul_le.trans (Nat.add_le_add hu hv),?_⟩
  intro f
  rw [AddChar.mul_apply,mul_assoc,hχ,mul_left_comm,hθ,mul_one]

omit [Fintype K] in
theorem small_inv {U : ℕ} {χ : AddChar K[X] ℂ} (h : Small U χ) : Small U χ⁻¹ := by
  obtain ⟨r,hr,hu,hχ⟩ := h
  exact ⟨r,hr,hu,fun f => by rw [AddChar.inv_apply,← mul_neg,hχ]⟩

theorem small_combined {v : LocalTuple K R} {b : ℝ → ℝ} (h : alpha b v ≠ 0) :
    Small R (combined v) := by
  refine ⟨_,(modulus_monic v).ne_zero,?_,combined_modulus v⟩
  by_contra hn
  exact h (if_neg hn)

theorem small_freq {v : Triple K R Q} (h : coeff v ≠ 0) :
    Small (R+Q+Q) (freq v) := by
  have h1 : alpha aLambda v.1 ≠ 0 := fun he => h (by simp [coeff,he])
  have h2 : alpha aLambda v.2.1 ≠ 0 := fun he => h (by simp [coeff,he])
  have h3 : alpha aH v.2.2 ≠ 0 := fun he => h (by simp [coeff,he])
  exact small_mul (small_mul (small_combined h1) (small_combined h2)) (small_combined h3)

end
end FunctionFieldSarkozy.Paper
