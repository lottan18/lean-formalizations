import GroupIntersective.LevelBound

/-! Nonzero frequencies for a common denominator in (12.5) and (12.10). -/
noncomputable section
open Real Finset
namespace GroupIntersective.Sparse

variable {Q t : ℕ} {D B X ξ : ℝ} {A : Finset ℤ} {P : Finset (ℕ × ℕ)}

def residue (Q : ℕ) (p : ℕ × ℕ) := p.2*(Q/p.1)

theorem residue_eq {p : ℕ × ℕ} (hq : 0 < Q) (hp : p ∈ fractions D) (hd : p.1 ∣ Q) :
    point p = (residue Q p:ℝ)/Q := by
  obtain ⟨q,a⟩ := p
  obtain ⟨h,_⟩ := mem_fractions.mp hp
  rw [point,div_eq_div_iff (by change (q:ℝ) ≠ 0; positivity) (by positivity)]
  change (a:ℝ)*Q = ((a*(Q/q):ℕ):ℝ)*q
  exact_mod_cast (show a*Q = a*(Q/q)*q by rw [mul_assoc,Nat.div_mul_cancel hd])

theorem residue_nonzero {p : ℕ × ℕ} (hq : 0 < Q) (hp : p ∈ fractions D) (hd : p.1 ∣ Q) :
    residue Q p ∈ (range Q).erase 0 := by
  obtain ⟨h1,h2⟩ := fraction_interval hp
  rw [residue_eq hq hp hd] at h1 h2
  exact mem_erase.mpr ⟨by
    intro he; rw [he,Nat.cast_zero,zero_div] at h1; exact lt_irrefl _ h1,
    mem_range.mpr (Nat.cast_lt.mp ((div_lt_one (by positivity)).mp h2))⟩

theorem residue_energy (A : Finset ℤ) (ξ : ℝ) (hq : 0 < Q)
    (h : ∀ p ∈ P, p ∈ fractions D ∧ p.1 ∣ Q) :
    energy A ξ P ≤ ∑ a ∈ (range Q).erase 0, ‖indicatorHat A (a/(Q:ℝ)+ξ)‖^2 := by
  have hinj : Set.InjOn (residue Q) (P : Set (ℕ × ℕ)) := by
    intro p hp z hz he
    apply point_unique (h p hp).1 (h z hz).1
    rw [residue_eq hq (h p hp).1 (h p hp).2,residue_eq hq (h z hz).1 (h z hz).2,he]
  have hsub : P.image (residue Q) ⊆ (range Q).erase 0 := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact residue_nonzero hq (h p hp).1 (h p hp).2
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => sq_nonneg _))
  rw [sum_image hinj]
  exact (sum_congr rfl fun p hp => by rw [residue_eq hq (h p hp).1 (h p hp).2]).le

theorem zero_divides {p : ℕ × ℕ} (h : InClass D B t 0 p) :
    p.1 ∣ firstModulus t B := by
  obtain ⟨q,a⟩ := p
  obtain ⟨h,hs,hd⟩ := h
  obtain ⟨hq,_⟩ := mem_fractions.mp h
  have hv := divide (show 0 < q by omega) B
  change kappa q B - 1 = 0 at hd
  rw [kappa,Nat.add_sub_cancel,card_eq_zero] at hd
  change star q = t at hs
  simpa [secondModulus,hd,hs] using hv

theorem equation_12_10 (A : Finset ℤ) (ξ : ℝ) (ht : t ≠ 0) (h : ∀ p ∈ P, InClass D B t 0 p) :
    let Q := firstModulus t B
    energy A ξ P ≤ ∑ a ∈ (range Q).erase 0, ‖indicatorHat A (a/(Q:ℝ)+ξ)‖^2 :=
  residue_energy A ξ (first_pos ht B) (D:=D) fun p hp => ⟨(h p hp).1,zero_divides (h p hp)⟩

theorem slice_card (A : Finset ℤ) [NeZero Q] (b : ZMod Q) :
    (slice A b).card = (fiber A b).card := by
  rw [fiber_eq_lift,card_image_of_injective _ (lift_injective b)]

theorem sum_slice_card (A : Finset ℤ) (Q : ℕ) [NeZero Q] :
    ∑ b : ZMod Q, ((slice A b).card:ℝ) = A.card := by
  simpa only [slice_card,sum_const,nsmul_eq_mul,mul_one] using fiber_sum A Q (fun _ => (1:ℝ))

theorem common_modulus (ξ : ℝ) (hx : 0 < X) (hq : 0 < Q) (hq' : (Q:ℝ) ≤ X)
    (h : ∀ p ∈ P, p ∈ fractions D ∧ p.1 ∣ Q) :
    energy A ξ P ≤ 4 * (density A X)^2 * X^2 ∨ DenseFiber A X Q (2*density A X) := by
  let : NeZero Q := ⟨hq.ne'⟩
  apply or_iff_not_imp_right.mpr
  intro hno
  have ha : 0 ≤ density A X := by unfold density; positivity
  have hQr : 0 < (Q:ℝ) := Nat.cast_pos.mpr hq
  have hb (b : ZMod Q) : ((slice A b).card:ℝ) ≤ 2*density A X*(X/Q+1) := by
    have hs : ((slice (box X) b).card:ℝ) ≤ X/Q+1 := by
      linarith [(abs_le.mp (slice_length b hx.le)).2]
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [slice_card,slice_card]
    exact le_of_not_gt fun he => hno ⟨b,he⟩
  apply (residue_energy A ξ hq h).trans
  apply (sum_le_sum_of_subset_of_nonneg (erase_subset 0 (range Q))
    (fun _ _ _ => sq_nonneg _)).trans
  rw [equation_12_6]
  calc
    _ ≤ Q * ∑ b : ZMod Q, 2*density A X*(X/Q+1) * ((slice A b).card:ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hQr.le
      apply sum_le_sum
      intro b _
      rw [sq]
      exact mul_le_mul ((indicatorHat_le _ _).trans (hb b)) (indicatorHat_le _ _)
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum,sum_slice_card,show (A.card:ℝ) = density A X * X from
        (div_mul_cancel₀ _ hx.ne').symm]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hq' (show 0 ≤ density A X ^ 2 from sq_nonneg _)]

end GroupIntersective.Sparse
