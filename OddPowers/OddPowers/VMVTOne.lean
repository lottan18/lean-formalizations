import OddPowers.VMVTReduce
import OddPowers.VMVTScale

/-! Degree one in the p-adic mean value induction.
Distinct residue classes are exactly orthogonal for the weighted
second moment. Within each class one digit is removed by rescaling. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace OddPowers.VMVT
namespace DegreeOne

variable {p H i j : ℕ} {Ω : Type} [Fintype Ω] {t : ℕ → ℕ} {w : Ω → ℝ}
  {f : ℕ → Ω → ℂ} {S : Finset ℕ}

omit [Fintype Ω] in
lemma first_digit (hp : p.Prime) (hH : 1 ≤ H) (hr : Rich p 1 H t w f S) :
    Moves p 1 w f S (fun i => (t i:ℤ)) := by
  obtain ⟨F,hF,h⟩ := hr
  have h₁ := h 1 (by simp) ((p:ℤ)^(H-1))
  rw [one_mul] at h₁
  apply h₁.congr
  intro i _
  rw [phase_reduce hp hH,phase_equal hp,pow_one]
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  let g := Int.castRingHom (ZMod p)
  change g ((F 1).eval (t i:ℤ)) = g (t i:ℤ)
  rw [←Polynomial.eval₂_at_apply,Polynomial.eval₂_eq_eval_map]
  have ht : Polynomial.map g (F 1) = Polynomial.X := by simpa using hF 1 (by simp)
  rw [ht,Polynomial.eval_X]

lemma char_ne (hp : p.Prime) (h : i%p ≠ j%p) : phase p 1 i ≠ phase p 1 j := by
  intro he
  rw [phase_equal hp,pow_one,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
    ZMod.natCast_eq_natCast_iff] at he
  exact h he

def inner (w : Ω → ℝ) (f : ℕ → Ω → ℂ) (i j : ℕ) :=
  ∑ x, (w x:ℂ) * f i x * conj (f j x)

lemma unit_cancel (u : ℂ) (h : ‖u‖=1) : u * conj u=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  simp

lemma orthogonal (hp : p.Prime) (hH : 1 ≤ H) (hr : Rich p 1 H t w f S)
    (hi : i ∈ S) (hj : j ∈ S) (hne : t i % p ≠ t j % p) : inner w f i j=0 := by
  obtain ⟨σ,u,hu,hw,hf⟩ := first_digit hp hH hr
  let χ (a : ℕ) := phase p 1 (t a)
  let Y (x : Ω) := (w x:ℂ) * f i x * conj (f j x)
  have he : χ j * inner w f i j = χ i * inner w f i j := by
    change χ j * (∑ x, Y x) = χ i * (∑ x, Y x)
    conv_lhs => rw [←Equiv.sum_comp σ Y]
    rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    calc
      _ = χ i * Y x * (u * conj u) * (χ j * conj (χ j)) := by
        unfold Y χ
        rw [hw,hf i hi,hf j hj,map_mul,map_mul]
        ring
      _ = _ := by rw [unit_cancel _ hu,unit_cancel _ (phase_norm _ _ _),mul_one,mul_one]
  by_contra h
  exact char_ne hp hne (mul_right_cancel₀ h he.symm)

lemma energy_inner (w : Ω → ℝ) (f : ℕ → Ω → ℂ) (S : Finset ℕ) :
    (energy 1 w f S:ℂ) = ∑ i ∈ S, ∑ j ∈ S, inner w f i j := by
  calc
    _ = ∑ x, ∑ i ∈ S, ∑ j ∈ S, (w x:ℂ) * f i x * conj (f j x) := by
      rw [energy,Complex.ofReal_sum]
      apply sum_congr rfl
      intro x _
      rw [show power 1=2 by decide,Complex.ofReal_mul,←Complex.normSq_eq_norm_sq,
        ←Complex.mul_conj,signal,map_sum]
      simp only [←mul_assoc,Finset.mul_sum,Finset.sum_mul]
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact sum_comm

def part (p : ℕ) (t : ℕ → ℕ) (S : Finset ℕ) (a : ℕ) :=
  S.filter fun i => t i%p=a

lemma residues (hp : p.Prime) (t : ℕ → ℕ) (S : Finset ℕ) :
    ∀ i ∈ S, t i%p ∈ range p := fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos)

lemma energy_parts (hp : p.Prime) (hH : 1 ≤ H) (hr : Rich p 1 H t w f S) :
    energy 1 w f S = ∑ a ∈ range p, energy 1 w f (part p t S a) := by
  apply Complex.ofReal_injective
  rw [energy_inner,Complex.ofReal_sum,
    ←sum_fiberwise_of_maps_to (g:=fun i => t i%p) (residues hp t S)
      (fun i => ∑ j ∈ S, inner w f i j)]
  apply sum_congr rfl
  intro a _
  rw [energy_inner]
  apply sum_congr rfl
  intro i hi
  symm
  apply sum_subset (filter_subset _ _)
  intro j hj hj'
  apply orthogonal hp hH hr (mem_filter.mp hi).1 hj
  intro he
  exact hj' (mem_filter.mpr ⟨hj,he.symm.trans (mem_filter.mp hi).2⟩)

lemma linear_one (hp : p.Prime) (H : ℕ) : Linear p 1 H 1 := by
  induction H with
  | zero =>
    intro Ω _ t w f S μ E _ _ _ _ hb
    rw [one_mul]
    apply hb S (Subset.refl _)
    exact ⟨0,fun i _ => by rw [pow_zero,Nat.mod_one]⟩
  | succ H ih =>
    intro Ω _ t w f S μ E hw hμ he hr hb
    rw [energy_parts hp (by omega) hr,show tri 1=1 by decide,pow_one,one_mul,mass,
      ←sum_fiberwise_of_maps_to (g:=fun i => t i%p) (residues hp t S) μ,Finset.mul_sum]
    apply sum_le_sum
    intro a _
    have hs : part p t S a ⊆ S := filter_subset _ _
    have ha : Ball p 1 t (part p t S a) := by
      refine ⟨a,?_⟩
      intro i hi
      rw [pow_one]
      exact (mem_filter.mp hi).2
    obtain ⟨u,hu,hb'⟩ := rescale hp le_rfl hp.two_le (by decide) (by omega)
      (hr.mono hs) (hb.mono hs) ha
    have h := ih u w f (part p t S a) μ E hw hμ he hu hb'
    rw [show tri 1=1 by decide,pow_one,one_mul] at h
    exact h

end DegreeOne

theorem critical_one {p : ℕ} (hp : p.Prime) : Critical p 1 := by
  intro ε hε
  refine ⟨1,le_rfl,?_⟩
  intro H Ω _ t w f S μ E hw hμ he hr hb
  have h := DegreeOne.linear_one hp H t w f S μ E hw hμ he hr hb
  have hm : 0 ≤ mass μ S := sum_nonneg fun i _ => hμ i
  rw [one_mul] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left he (Real.one_le_exp (by positivity))) (by positivity))

end OddPowers.VMVT
end
