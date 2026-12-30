import FunctionFieldSarkozy.Spectrum

/-! The coefficient calculation in Lemma 6.2. We keep the three factors
from the divisor bounds as a parameter D. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N X Y : ℕ} {χ θ ρ : AddChar K[X] ℂ}

omit [Fintype K] in
theorem Denominator.inv {r : K[X]} (hr : Denominator ρ r) : Denominator ρ⁻¹ r := by
  refine ⟨hr.1,?_⟩
  intro s
  rw [← hr.2]
  exact ⟨fun h => by simpa only [Period,inv_inv] using (show Period s ρ⁻¹ from h).inv,
    fun h => (show Period s ρ from h).inv⟩

omit [Fintype K] in
theorem cross_dvd : denom (χ⁻¹ * ρ) ∣ denom χ * denom ρ :=
  period_iff.mp (((period_denom χ).inv.dvd (dvd_mul_right _ _)).mul
    ((period_denom ρ).dvd (dvd_mul_left _ _)))

theorem product_pool {s r : K[X]} (hs : s.Monic) (hr : r.Monic) :
    (divisorPool (s*r)).card ≤ 2^(factors s).card * 2^(factors r).card := by
  have hu : factors (s*r) ⊆ factors s ∪ factors r := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    obtain ⟨hi,hm⟩ := (mem_primes.mp h).2
    apply mem_union.mpr
    rcases hi.prime.dvd_or_dvd hp' with h | h
    · exact Or.inl (mem_filter.mpr ⟨mem_primes.mpr
        ⟨natDegree_le_of_dvd h hs.ne_zero,hi,hm⟩,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_primes.mpr
        ⟨natDegree_le_of_dvd h hr.ne_zero,hi,hm⟩,h⟩)
  rw [← pow_add]
  exact (divisorPool_card _).trans (Nat.pow_le_pow_right (by norm_num)
    ((card_le_card hu).trans (card_union_le _ _)))

namespace Series
variable {A B D : ℝ} {S T : Series K}

theorem sum_fixed (U : Finset (AddChar K[X] ℂ)) (s d : K[X]) (hs : s.Monic) (hd : d.Monic)
    (hρ : Conductor N ρ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : ∀ χ ∈ U, denom χ = s ∧ denom (χ⁻¹*ρ) = d ∧
      ‖S.c χ‖ * size s ≤ A ∧ ‖T.c (χ⁻¹*ρ)‖ * size d ≤ B) :
    ∑ χ ∈ U, ‖S.c χ * T.c (χ⁻¹*ρ)‖ * size (denom ρ) ≤
      A*B*(size (GCDMonoid.gcd s (denom ρ))/size s) := by
  let r := denom ρ
  let g := GCDMonoid.gcd s r
  have hc : (U.card:ℝ) * size r ≤ size d * size g := by
    have hcount := lemma_6_1 U hs.ne_zero hd.ne_zero hρ.denominator.inv (by
      intro χ h
      obtain ⟨h₁,h₂,_⟩ := hu χ h
      rw [← h₁,← h₂]
      exact ⟨period_denom χ,by
        rw [show χ * ρ⁻¹ = (χ⁻¹ * ρ)⁻¹ by rw [mul_inv_rev,inv_inv,mul_comm]]
        exact (period_denom _).inv⟩)
    unfold size g r
    exact_mod_cast hcount
  have h₁ := size_pos s
  have h₂ := size_pos d
  have h₃ := size_pos r
  calc
    _ ≤ ∑ _χ ∈ U, (A/size s)*(B/size d)*size r := by
      apply sum_le_sum
      intro χ h
      obtain ⟨_,_,hS,hT⟩ := hu χ h
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul ((le_div_iff₀ h₁).mpr hS)
        ((le_div_iff₀ h₂).mpr hT) (norm_nonneg _) (by positivity)) h₃.le
    _ = A*B*(U.card*size r)/(size s * size d) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ A*B*(size d * size g)/(size s * size d) := by gcongr
    _ = A*B*(size g / size s) := by field_simp

def DivisorLimit (K : Type*) [Field K] [Fintype K] (N : ℕ) (D : ℝ) : Prop :=
  ∀ r : K[X], r.Monic → Squarefree r → r.natDegree ≤ N → (2:ℝ)^(factors r).card ≤ D

theorem sum_one_denom (U : Finset (AddChar K[X] ℂ)) (s : K[X])
    (hs : s.Monic) (hsq : Squarefree s) (hsN : s.natDegree ≤ N)
    (hρ : Conductor N ρ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hD : DivisorLimit K N D)
    (hu : ∀ χ ∈ U, denom χ = s ∧ Squarefree (denom (χ⁻¹*ρ)) ∧
      (denom (χ⁻¹*ρ)).Monic ∧ ‖S.c χ‖ * size s ≤ A ∧
      ‖T.c (χ⁻¹*ρ)‖ * size (denom (χ⁻¹*ρ)) ≤ B) :
    ∑ χ ∈ U, ‖S.c χ * T.c (χ⁻¹*ρ)‖ * size (denom ρ) ≤
      (D*D*(A*B))*(size (GCDMonoid.gcd s (denom ρ))/size s) := by
  let r := denom ρ
  let W := size (GCDMonoid.gcd s r)/size s
  let P := divisorPool (s*r)
  have hx (χ) (hχ : χ ∈ U) : denom (χ⁻¹*ρ) ∈ P := by
    obtain ⟨he,hh,hm,_⟩ := hu χ hχ
    exact mem_divisorPool (hs.mul hρ.monic) hm hh (by rw [← he]; exact cross_dvd)
  have hcard : (P.card:ℝ) ≤ D*D := by
    apply le_trans (b := (2:ℝ)^(factors s).card * 2^(factors r).card)
    · exact_mod_cast product_pool hs hρ.monic
    · have hs' := hD s hs hsq hsN
      exact mul_le_mul hs' (hD r hρ.monic hρ.sq hρ.degree) (by positivity)
        (le_trans (by positivity) hs')
  rw [← sum_fiberwise_of_maps_to hx]
  calc
    _ ≤ ∑ _d ∈ P, A*B*W := by
      apply sum_le_sum
      intro d hd
      apply sum_fixed _ s d hs (divisorPool_monic hd) hρ ha hb
      intro χ hχ
      obtain ⟨hh,he⟩ := mem_filter.mp hχ
      obtain ⟨h₁,_,_,h₂,h₃⟩ := hu χ hh
      exact ⟨h₁,he,h₂,he ▸ h₃⟩
    _ = P.card*(A*B*W) := by simp
    _ ≤ D*D*(A*B*W) := mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (by positivity) (div_nonneg (size_pos _).le (size_pos _).le))
    _ = _ := by unfold W r; ring

end Series
end
end FunctionFieldSarkozy.Paper
