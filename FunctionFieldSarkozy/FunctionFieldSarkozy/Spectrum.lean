import FunctionFieldSarkozy.GCDSum

/-! Finite Ramanujan expansions and their denominator estimates, §§6–8. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N X Y : ℕ} {χ θ ρ : AddChar K[X] ℂ}

def denom (χ : AddChar K[X] ℂ) := normalize (Submodule.IsPrincipal.generator (periods χ))

omit [Fintype K] in
theorem period_iff {r : K[X]} : Period r χ ↔ denom χ ∣ r := by
  unfold denom
  rw [normalize_dvd_iff]
  exact Submodule.IsPrincipal.mem_iff_generator_dvd (periods χ)

omit [Fintype K] in
theorem period_denom (χ : AddChar K[X] ℂ) : Period (denom χ) χ :=
  period_iff.mpr (dvd_refl _)

omit [Fintype K] in
theorem denom_eq {r : K[X]} (h : Denominator χ r) : denom χ = r := by
  apply denominator_unique _ h
  refine ⟨?_,fun _ => period_iff⟩
  have hh := ne_zero_of_dvd_ne_zero h.1.ne_zero
    (period_iff.mp (show Period r χ from (h.2 _).mpr (dvd_refl _)))
  exact monic_normalize (fun he => hh (normalize_eq_zero.mpr he))

structure Conductor (X : ℕ) (χ : AddChar K[X] ℂ) : Prop where
  monic : (denom χ).Monic
  sq : Squarefree (denom χ)
  degree : (denom χ).natDegree ≤ X

omit [Fintype K] in
theorem Conductor.denominator (h : Conductor X χ) : Denominator χ (denom χ) :=
  ⟨h.monic,fun _ => period_iff⟩

omit [Fintype K] in
theorem Conductor.small (h : Conductor X χ) : Small X χ :=
  ⟨denom χ,h.monic.ne_zero,h.degree,period_denom χ⟩

theorem Conductor.mul (h : Conductor X χ) (g : Conductor Y θ) : Conductor (X+Y) (χ*θ) := by
  have he := small_mul h.small g.small
  obtain ⟨r,hr,hd⟩ := denominator_exists he
  have he1 := (period_denom χ).dvd
    (dvd_primorial h.monic h.sq (show (denom χ).natDegree ≤ X+Y by have := h.degree; omega))
  have he2 := (period_denom θ).dvd
    (dvd_primorial g.monic g.sq (show (denom θ).natDegree ≤ X+Y by have := g.degree; omega))
  have him := (primorial_squarefree K (X+Y)).squarefree_of_dvd (period_iff.mp (he1.mul he2))
  exact ⟨by rw [denom_eq hr]; exact hr.1,him,by rw [denom_eq hr]; exact hd⟩

structure Series (K : Type*) [Field K] where
  supp : Finset (AddChar K[X] ℂ)
  c : AddChar K[X] ℂ → ℂ

namespace Series
variable {A B : ℝ} {S T : Series K}

def Represents (S : Series K) (w : K[X] → ℝ) : Prop :=
  ∀ f, (w f:ℂ) = ∑ χ ∈ S.supp, S.c χ * χ f

def Controlled (S : Series K) (X : ℕ) (A : ℝ) : Prop :=
  ∀ χ ∈ S.supp, Conductor X χ ∧ ‖S.c χ‖ * size (denom χ) ≤ A

theorem controlled_sum (hs : S.Controlled X A) (ha : 0 ≤ A) :
    ∑ χ ∈ S.supp, ‖S.c χ‖ ≤ (Fintype.card K:ℝ)^(X+1) * A := by
  have hh (χ) (hχ : χ ∈ S.supp) : denom χ ∈ box K X := mem_box.mpr (hs χ hχ).1.degree
  rw [← sum_fiberwise_of_maps_to hh]
  apply le_trans (b:=∑ _s ∈ box K X, A) _ (by simp [card_box])
  apply sum_le_sum
  intro s _
  let U := S.supp.filter (fun χ => denom χ = s)
  rcases U.eq_empty_or_nonempty with he | ⟨χ,hχ⟩
  · change ∑ χ ∈ U, ‖S.c χ‖ ≤ A
    rwa [he,sum_empty]
  obtain ⟨hχ',hχs⟩ := mem_filter.mp hχ
  have hm : s.Monic := hχs ▸ (hs χ hχ').1.monic
  have hc : (U.card:ℝ) ≤ size s := by
    unfold size
    exact_mod_cast periodic_card U hm.ne_zero (fun θ hθ => by
      rw [← (mem_filter.mp hθ).2]
      exact period_denom θ)
  apply le_of_mul_le_mul_right _ (size_pos s)
  rw [sum_mul]
  calc
    _ ≤ ∑ _χ ∈ U, A := by
      refine sum_le_sum ?_
      intro θ hθ
      rw [← (mem_filter.mp hθ).2]
      exact (hs θ (mem_filter.mp hθ).1).2
    _ = U.card * A := by simp
    _ ≤ _ := by rw [mul_comm A]; exact mul_le_mul_of_nonneg_right hc ha

def times (S T : Series K) : Series K where
  supp := (S.supp ×ˢ T.supp).image (fun u => u.1*u.2)
  c := fun ρ => ∑ χ ∈ S.supp, if χ⁻¹*ρ ∈ T.supp then S.c χ * T.c (χ⁻¹*ρ) else 0

theorem times_conductor (hs : ∀ χ ∈ S.supp, Conductor X χ) (ht : ∀ χ ∈ T.supp, Conductor Y χ)
    (hρ : ρ ∈ (S.times T).supp) : Conductor (X+Y) ρ := by
  obtain ⟨⟨χ,θ⟩,hh,rfl⟩ := mem_image.mp hρ
  exact (hs χ (mem_product.mp hh).1).mul (ht θ (mem_product.mp hh).2)

omit [Fintype K] in
theorem times_represents {w v : K[X] → ℝ} (hs : S.Represents w) (ht : T.Represents v) :
    (S.times T).Represents (fun f => w f * v f) := by
  intro f
  rw [Complex.ofReal_mul,hs,ht,sum_mul_sum]
  change _ = ∑ ρ ∈ (S.times T).supp,
    (∑ χ ∈ S.supp, if χ⁻¹*ρ ∈ T.supp then S.c χ * T.c (χ⁻¹*ρ) else 0) * ρ f
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s:=(S.times T).supp)]
  apply sum_congr rfl
  intro χ hχ
  rw [← sum_filter]
  refine sum_bij (fun θ _ => χ*θ) ?_ ?_ ?_ ?_
  · intro θ hθ
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(χ,θ),mem_product.mpr ⟨hχ,hθ⟩,rfl⟩,
      by rwa [inv_mul_cancel_left]⟩
  · exact fun _ _ _ _ he => mul_left_cancel he
  · intro ρ hρ
    exact ⟨χ⁻¹*ρ,(mem_filter.mp hρ).2,mul_inv_cancel_left _ _⟩
  · intro θ _
    rw [inv_mul_cancel_left,AddChar.mul_apply]
    ring

end Series
end
end FunctionFieldSarkozy.Paper
