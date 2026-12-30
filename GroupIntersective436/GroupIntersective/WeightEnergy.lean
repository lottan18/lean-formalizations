import GroupIntersective.Geometric

/-! The Parseval calculation for the even weight, for the second case of
Lemma 10.1. Strict monotonicity ensures that atoms on each side are distinct. -/
noncomputable section
open Real Finset Polynomial GroupIntersective.Sieve MeasureTheory
open scoped Classical
namespace GroupIntersective
variable {h : ℤ[X]} (hi : IsIntersective h) (hs : PositiveShape h) {ℓ : ℕ}
  (hℓ : 0 < ℓ) {w : ℝ → ℝ} {X Y U : ℝ}
include hs hℓ

theorem weight_atom {n : ℤ} (hn : n ∈ siftedBox (auxiliary hi ℓ) U Y) :
    let f := auxiliary hi ℓ
    weight w f U X Y (f.eval n) = J f U * smoothD w f X n := by
  intro f
  have hp : 0 < f.eval n := (signed_terms hi hs hℓ hn).1
  unfold weight
  rw [sum_eq_single_of_mem n hn]
  · rw [if_pos rfl,if_neg (by omega),add_zero]
  intro m hm hmn
  have hp' : 0 < f.eval m := (signed_terms hi hs hℓ hm).1
  have hne : f.eval n ≠ f.eval m := by
    intro he
    have hnm := (auxiliary_strict hi hs hℓ).injOn (show (n:ℝ) ∈ Set.Ici 1 from
      (mem_siftedBox hn).1) (show (m:ℝ) ∈ Set.Ici 1 from (mem_siftedBox hm).1)
      (by rw [evalR_int,evalR_int,he])
    exact hmn (by exact_mod_cast hnm.symm)
  rw [if_neg hne,if_neg (by omega),add_zero]

theorem weight_energy (he : evalR (auxiliary hi ℓ) Y = X) (t : ℝ) :
    let f := auxiliary hi ℓ
    (∫ ξ in Set.Icc t (t+1), ‖weightHat w f U X Y ξ‖^2) =
      2*J f U^2 * ∑ n ∈ siftedBox f U Y, smoothD w f X n ^ 2 := by
  intro f
  let A := siftedBox f U Y
  let B := Icc (-⌊X⌋) ⌊X⌋
  let d := smoothD w f X
  let g := weight w f U X Y
  let P := fun m n : ℤ => g m *
    ((if m = f.eval n then d n else 0) + (if m = -f.eval n then d n else 0))
  have hpair (n : ℤ) (hn : n ∈ A) : ∑ m ∈ B, P m n = 2*J f U*d n^2 := by
    have hpos : 0 < f.eval n := (signed_terms hi hs hℓ hn).1
    have ht := mem_siftedBox hn
    have hh : ((f.eval n:ℤ):ℝ) ≤ X := by
      rw [← evalR_int,← he]
      exact (auxiliary_strict hi hs hℓ).monotoneOn ht.1 (ht.1.trans ht.2) ht.2
    have hu := Int.le_floor.mpr hh
    have h1 : f.eval n ∈ B := mem_Icc.mpr (by omega)
    have h2 : -f.eval n ∈ B := mem_Icc.mpr (by omega)
    have hgn : g (f.eval n) = J f U*d n := weight_atom hi hs hℓ hn
    have hge : g (-f.eval n) = g (f.eval n) := weight_even _ _ _ _ _ _
    simp only [P,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
      if_pos h1,if_pos h2,hge,hgn]
    ring
  have hrow (m : ℤ) : ‖(g m:ℂ)‖^2 = J f U * ∑ n ∈ A, P m n := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,sq]
    unfold P
    rw [← mul_sum,mul_left_comm]
    rfl
  unfold weightHat
  rw [parseval]
  change ∑ m ∈ B, ‖(g m:ℂ)‖^2 = _
  simp_rw [hrow]
  rw [← mul_sum,sum_comm,sum_congr rfl hpair,← mul_sum]
  unfold d A
  ring

theorem weight_energy_le (hw : SmoothWeight w) (hY : 2 ≤ Y)
    (he : evalR (auxiliary hi ℓ) Y = X) (t : ℝ) :
    let f := auxiliary hi ℓ
    (∫ ξ in Set.Icc t (t+1), ‖weightHat w f U X Y ξ‖^2) ≤
      2*J f U^2 * (Y * (4*(h.natDegree:ℝ)^2 * (X/Y))^2) := by
  intro f
  rw [weight_energy hi hs hℓ he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let B := 4*(h.natDegree:ℝ)^2 * (X/Y)
  calc
    _ ≤ ∑ _n ∈ siftedBox f U Y, B^2 := by
      apply sum_le_sum
      intro n hn
      have hp : 0 < Dweight f n := (signed_terms hi hs hℓ hn).2
      have hb : Dweight f n ≤ B := by
        have ht := equation_8_11 hi hs hℓ hY (mem_siftedBox hn)
        unfold B
        rw [← he]
        exact ht.1.trans ht.2
      exact pow_le_pow_left₀ (mul_nonneg hp.le (hw.range _).1)
        ((mul_le_of_le_one_right hp.le (hw.range _).2).trans hb) 2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
        (box_card_le (by linarith))

end GroupIntersective
