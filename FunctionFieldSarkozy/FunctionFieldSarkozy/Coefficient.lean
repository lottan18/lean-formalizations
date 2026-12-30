import FunctionFieldSarkozy.Squarefree

/-! The factor μ(r)/φ(r) in §§3–7 and exact truncation at small denominators. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {R N : ℕ}

def periods (χ : AddChar K[X] ℂ) : Ideal K[X] where
  carrier := {s | ∀ f, χ (s*f) = 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb f
    rw [add_mul,AddChar.map_add_eq_mul,ha f,hb f,mul_one]
  smul_mem' := by
    intro a b hb f
    rw [smul_eq_mul,mul_assoc,mul_left_comm,hb]

omit [Fintype K] in
theorem denominator_exists {χ : AddChar K[X] ℂ} (h : Small R χ) :
    ∃ r : K[X], Denominator χ r ∧ r.natDegree ≤ R := by
  obtain ⟨s,hs,hd,hh⟩ := h
  let r := Submodule.IsPrincipal.generator (periods χ)
  have he (t : K[X]) : (∀ f, χ (t*f) = 1) ↔ normalize r ∣ t := by
    rw [normalize_dvd_iff]
    exact Submodule.IsPrincipal.mem_iff_generator_dvd (periods χ)
  have hr : r ≠ 0 := by
    intro hr
    have hd := (he s).mp hh
    simp [hr,hs] at hd
  exact ⟨normalize r,⟨monic_normalize hr,he⟩,(natDegree_le_of_dvd ((he s).mp hh) hs).trans hd⟩

def muOverPhi (r : K[X]) : ℝ :=
  if Squarefree r then
    ∏ p ∈ primes K r.natDegree, if p ∣ r then aLambda ((Fintype.card K:ℝ)^p.natDegree) else 1
  else 0

theorem alpha_eq (v : LocalTuple K R) :
    alpha aLambda v = if (modulus v).natDegree ≤ R then muOverPhi (modulus v) else 0 := by
  unfold alpha
  split
  next hd =>
    have hs := (primorial_squarefree K R).squarefree_of_dvd (modulus_dvd_primorial v)
    rw [muOverPhi,if_pos hs]
    let g := fun p : K[X] => if p ∣ modulus v then aLambda ((Fintype.card K:ℝ)^p.natDegree) else 1
    have he : ∏ p ∈ primes K (modulus v).natDegree, g p = ∏ p ∈ primes K R, g p := by
      refine prod_subset (primes_mono hd) ?_
      intro p hp hn
      have h : ¬p ∣ modulus v := fun h => hn (mem_primes.mpr
        ⟨natDegree_le_of_dvd h (modulus_monic v).ne_zero,(mem_primes.mp hp).2⟩)
      exact if_neg h
    refine Eq.trans ?_ he.symm
    rw [← prod_attach (primes K R) g]
    apply prod_congr rfl
    intro p _
    unfold g
    rw [active_iff v p,res_card,Nat.cast_pow]
    split
    next h => exact (if_neg (not_not.mpr h)).symm
    · rfl
  · rfl

def lambdaCoefficient (R : ℕ) (ρ : AddChar K[X] ℂ) : ℝ :=
  ∑ v : LocalTuple K R, if combined v = ρ then alpha aLambda v else 0

theorem lambdaCoefficient_eq {ρ : AddChar K[X] ℂ} {r : K[X]} (hr : Denominator ρ r) (R : ℕ) :
    lambdaCoefficient R ρ = if r.natDegree ≤ R then muOverPhi r else 0 := by
  unfold lambdaCoefficient
  by_cases hex : ∃ v : LocalTuple K R, combined v = ρ
  · obtain ⟨v,rfl⟩ := hex
    rw [sum_eq_single v,if_pos rfl,alpha_eq,denominator_unique (denominator_combined v) hr]
    · intro w _ hw
      exact if_neg (fun he => hw (combined_injective he))
    · simp
  · rw [sum_eq_zero (fun v _ => if_neg (show combined v ≠ ρ from fun h => hex ⟨v,h⟩))]
    split
    next hd =>
      have hn : ¬Squarefree r := fun hs => hex (has_tuple hr hs hd)
      simp [muOverPhi,hn]
    · rfl

end
end FunctionFieldSarkozy.Paper
