import Progressions.Pullback

open Finset Filter PrimeLattice
noncomputable section
namespace Progressions
variable {d N : ℕ} [NeZero N]

theorem mass_mono {f g : Box d N → ℝ} (h : ∀ x, f x ≤ g x) : mass f ≤ mass g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

theorem mass_translate (f : Box d N → ℝ) (a : Box d N) :
    mass (fun x => f (x + a)) = mass f := by
  unfold mass
  rw [show (∑ x, f (x+a)) = ∑ x, f x from Equiv.sum_comp (Equiv.addRight a) f]

theorem mass_sum {ι : Type*} (s : Finset ι) (f : ι → Box d N → ℝ) :
    mass (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, mass (f j) := by
  unfold mass
  rw [sum_comm,sum_div]

theorem mass_const (c : ℝ) : mass (N:=N) (d:=d) (fun _ => c) = c := by
  have hN : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [mass,sum_const,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,mul_div_cancel_left₀ _ (by positivity : (N:ℝ)^d ≠ 0)]

theorem mass_sub (f g : Box d N → ℝ) :
    mass (fun x => f x - g x) = mass f - mass g := by
  simp [mass,sum_sub_distrib,sub_div]

theorem mass_smul (c : ℝ) (f : Box d N → ℝ) :
    mass (fun x => c * f x) = c * mass f := by
  simp [mass,← mul_sum,mul_div_assoc]

theorem mass_div (c : ℝ) (f : Box d N → ℝ) :
    mass (fun x => f x / c) = mass f / c := by
  simp [mass,← sum_div,div_right_comm]

theorem avg_translates {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : Box d N → ℝ) (a : ι → Box d N) :
    mass (fun x => (∑ i, f (x + a i)) / Fintype.card ι) = mass f := by
  rw [mass_div,mass_sum (f:=fun i x => f (x + a i))]
  simp only [mass_translate,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

variable {k W m : ℕ} {P : Family d k} {δ : ℝ}

theorem mass_lower (hp : Vanishes P) (hw : 0 < W) (hδ : 0 < δ)
    [NeZero m] (C : Choices (coeffs P) m (δ/4))
    (g : Box d N → ℝ) (hg : Bounded g (fun _ => 1)) (hd : δ ≤ mass g) (r : ℕ) :
    (δ/4)^k * (δ/2) ≤ ∑ E, mass (productAt P W (r*C.t E) g) := by
  have h := mass_mono (pullback_bound hp hw hδ C g hg r)
  dsimp only at h
  rw [mass_smul,mass_sub,mass_const,
    avg_translates g (fun v : DigitGrid d (commonPolynomialDegree P) m =>
      transport W r N (gridEmbed v)),mass_sum (f:=fun E x =>
      productAt P W (r*C.t E) g (x + transport W r N (C.z E)))] at h
  simp only [mass_translate] at h
  exact (mul_le_mul_of_nonneg_left (by linarith : δ/2 ≤ mass g - δ/2)
    (by positivity : 0 ≤ (δ/4)^k)).trans h

theorem dilated_sum {M T t : ℕ} (ht : 0 < t) (htT : t ≤ T)
    (f : ℕ → ℝ) (hn : ∀ y, 0 ≤ f y) :
    ∑ r ∈ Icc 1 (M/T), f (r*t) ≤ ∑ y ∈ Icc 1 M, f y := by
  have hs : (Icc 1 (M/T)).image (fun r => r*t) ⊆ Icc 1 M := by
    intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    have ⟨hl,hu⟩ := mem_Icc.mp hr
    exact mem_Icc.mpr ⟨Nat.mul_pos hl ht,(Nat.mul_le_mul hu htT).trans (Nat.div_mul_le_self M T)⟩
  rw [← sum_image (f:=f) (s:=Icc 1 (M/T)) (g:=fun r => r*t)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right ht h)]
  exact sum_le_sum_of_subset_of_nonneg hs (fun y _ _ => hn y)

end Progressions
