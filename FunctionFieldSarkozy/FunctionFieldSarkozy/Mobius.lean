import FunctionFieldSarkozy.Shifted

/-! The squarefree, prime-by-prime Möbius step in Corollary 9.1. -/
namespace FunctionFieldSarkozy.Paper.Tail
open Polynomial Finset
open scoped Classical
noncomputable section

variable {A : Type*} [CommRing A] [Fintype A]
abbrev Site (A : Type*) [CommRing A] := AddChar A ℂ × AddChar A ℂ × AddChar A ℂ

def admissible (w v : Site A) : Prop :=
  v.1 * v.2.1 * v.2.2 = w.1 * w.2.1 * w.2.2 ∧
  same v.1 w.1 ∧ same v.2.1 w.2.1 ∧ same v.2.2 w.2.2

def siteTerm (w v : Site A) := if admissible w v then v.1 1 * v.2.1 (-1) else 0

theorem remove_third (a b c χ θ : AddChar A ℂ) :
    ∑ ψ, siteTerm (a,b,c) (χ,θ,ψ) =
      if same ((χ*θ)⁻¹*(a*b*c)) c then pairTerm a b χ θ else 0 := by
  have he (ψ) : siteTerm (a,b,c) (χ,θ,ψ) =
      if ψ = (χ*θ)⁻¹*(a*b*c) then (if same ψ c then pairTerm a b χ θ else 0) else 0 := by
    simp only [siteTerm,admissible,pairTerm,eq_inv_mul_iff_mul_eq]
    by_cases h : χ * θ * ψ = a * b * c <;> by_cases hc : same ψ c <;> simp [h,hc]
  simp only [he,Fintype.sum_ite_eq']

theorem mobius_site (a b c : AddChar A ℂ) :
    ∑ v, siteTerm (a,b,c) v =
      if c = 1 then constrained a b (a*b*c) else
        S a 1 * S b (-1) - constrained a b (a*b*c) := by
  have ht : S a 1 * S b (-1) = ∑ χ, ∑ θ, pairTerm a b χ θ := by
    unfold S
    rw [Finset.sum_mul_sum]
    refine sum_congr rfl fun χ _ => sum_congr rfl fun θ _ => ?_
    by_cases ha : same χ a <;> by_cases hb : same θ b <;> simp [ha,hb,pairTerm]
  simp only [Fintype.sum_prod_type,remove_third,ht,constrained,same,inv_mul_eq_one]
  split
  · next h => simp only [h,iff_true]
  next h =>
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun χ _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun θ _ => ?_
    by_cases he : χ*θ = a*b*c <;> simp [he,h]

theorem trivial_site (c : AddChar A ℂ) :
    ∑ v, siteTerm (1,1,c) v = 1 := by
  have he (v : Site A) : admissible (1,1,c) v ↔ v = (1,1,c) := by
    rcases v with ⟨χ,θ,ψ⟩
    simp only [admissible,same,iff_true,Prod.mk.injEq]
    constructor
    · rintro ⟨e,rfl,rfl,_⟩
      exact ⟨rfl,rfl,mul_left_cancel e⟩
    · rintro ⟨rfl,rfl,rfl⟩
      simp
  simp [siteTerm,he]

def localTau (χ : AddChar A ℂ) : ℝ := if χ = 1 then 1 else 2

theorem local_corollary [Nontrivial A] (h : (2:A) ≠ 0) (w : Site A) :
    ‖∑ v, siteTerm w v‖ ≤ localTau w.1 ^ 3 * localTau w.2.1 ^ 3 := by
  rcases w with ⟨a,b,c⟩
  by_cases ht : a = 1 ∧ b = 1
  · obtain ⟨rfl,rfl⟩ := ht
    simp [trivial_site,localTau]
  have he : (4:ℝ) ≤ localTau a ^ 3 * localTau b ^ 3 := by
    by_cases ha : a = 1
    · have hb : b ≠ 1 := fun h => ht ⟨ha,h⟩
      norm_num [localTau,ha,hb]
    by_cases hb : b = 1 <;> norm_num [localTau,ha,hb]
  refine le_trans ?_ he
  rw [mobius_site]
  split
  · exact (lemma_9_1 h _ _ _).trans (by norm_num)
  have h1 : ‖S a 1‖ ≤ 1 := by simpa using norm_S a 1
  have h2 : ‖S b (-1)‖ ≤ 1 := by simpa using norm_S b (-1)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one)
    (lemma_9_1 h _ _ _)).trans (by norm_num)

end
end FunctionFieldSarkozy.Paper.Tail
