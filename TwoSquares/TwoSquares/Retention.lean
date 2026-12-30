import TwoSquares.Construction

/-! Section 3, (9)–(10). Delete the zero frequency and the frequencies
above N. Normalize the actual retained weights by their own mass. -/
noncomputable section
namespace TwoSquares.Window
open Finset Real

variable {H : ℝ} (D : Window H)

def fibre (H : ℝ) (p : ℕ × ℕ) (d v : ℕ) : ℝ :=
  if d = freq p v then gauss H v else 0

theorem fibre_sum (h : 0 < H) (p : ℕ × ℕ) (d : ℕ) : Summable (fibre H p d) := by
  refine Summable.of_nonneg_of_le (fun v => ?_) ?_ (gauss_summable h)
  · exact ite_nonneg (gauss_pos _ _).le le_rfl
  · intro v
    unfold fibre
    split
    · exact le_rfl
    · exact (gauss_pos _ _).le

def raw (d : ℕ) : ℝ := ∑ p ∈ D.points, D.w p * ∑' v, fibre H p d v
def massN (N : ℕ) := ∑ d ∈ spectrum N, D.raw d
def retained (N d : ℕ) := if d ∈ spectrum N then D.raw d / D.massN N else 0

theorem raw_nonneg (d : ℕ) : 0 ≤ D.raw d :=
  sum_nonneg fun p hp => mul_nonneg (D.nonneg p hp)
    (tsum_nonneg fun _ => ite_nonneg (gauss_pos _ _).le le_rfl)

theorem fibre_test (h : 0 < H) (p : ℕ × ℕ) (N : ℕ) (f : ℕ → ℝ) :
    HasSum (fun v => if freq p v ∈ spectrum N then gauss H v * f (freq p v) else 0)
      (∑ d ∈ spectrum N, (∑' v, fibre H p d v) * f d) := by
  have hs := hasSum_sum (s := spectrum N)
    (f := fun d v => fibre H p d v * f d)
    (fun d _ => ((fibre_sum h p d).hasSum.mul_right (f d)))
  simpa [fibre, ite_mul] using hs

theorem removed (h : 0 < H) {p : ℕ × ℕ} (hp : p ∈ D.points) (N v : ℕ)
    (hv : freq p v ∉ spectrum N) : gauss H v ≤ lost H N v := by
  by_cases h0 : v = 0
  · subst v
    have ht : 0 < tailFactor H N := exp_pos _
    simp only [lost, gauss, ↓reduceIte, pow_zero, mul_one]
    linarith
  have he : N < freq p v := by
    by_contra! he
    exact hv (mem_spectrum.mpr ⟨⟨Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero h0) _) (D.lower p hp),he⟩,
      freq_repr p v⟩)
  have hb := gauss_tail h (D.upper p hp) he
  rw [lost, if_neg h0, zero_add, mul_assoc]
  linarith [(gauss_pos H v)]

theorem raw_test (h : 0 < H) (N : ℕ) (θ : ℝ) :
    D.transform θ * Z H ≤ (∑ d ∈ spectrum N, D.raw d * cosine d θ) + loss H N := by
  have he (p : ℕ × ℕ) (hp : p ∈ D.points) :
      series H p θ ≤ (∑ d ∈ spectrum N, (∑' v, fibre H p d v) * cosine d θ) + loss H N := by
    obtain ⟨hs,hl⟩ := lost_sum h N
    have hc := fibre_test h p N (fun d => cosine d θ)
    refine le_trans (hasSum_le (fun v => ?_) (cosine_summable h (freq p) θ).hasSum
      (hc.add hs.hasSum)) (add_le_add le_rfl hl)
    split
    · exact le_add_of_nonneg_right (lost_nonneg _ _ _)
    · rename_i hv
      rw [zero_add]
      exact (mul_le_of_le_one_right (gauss_pos _ _).le (cos_le_one _)).trans (D.removed h hp N v hv)
  have hsum := sum_le_sum (s:=D.points) fun p hp =>
    mul_le_mul_of_nonneg_left (he p hp) (D.nonneg p hp)
  simp only [mul_add, sum_add_distrib, ← sum_mul, D.mass, one_mul] at hsum
  rw [transform, div_mul_cancel₀ _ (Z_pos h).ne']
  simp only [raw, sum_mul, mul_assoc]
  rw [sum_comm (s:=spectrum N)]
  simpa only [mul_sum, mul_assoc] using hsum

theorem massN_bounds (h : 0 < H) (N : ℕ) :
    Z H - loss H N ≤ D.massN N ∧ D.massN N ≤ Z H := by
  constructor
  · have hh := D.raw_test h N 0
    rw [D.transform_zero h] at hh
    simpa [massN, sub_le_iff_le_add] using hh
  · have he (p : ℕ × ℕ) : (∑ d ∈ spectrum N, ∑' v, fibre H p d v) ≤ Z H := by
      have hc := fibre_test h p N (fun _ => 1)
      simp only [mul_one] at hc
      refine hasSum_le (fun v => ?_) hc (gauss_summable h).hasSum
      split
      · exact le_rfl
      · exact (gauss_pos _ _).le
    unfold massN raw
    rw [sum_comm]
    simpa only [← mul_sum, ← sum_mul, D.mass, one_mul] using
      (sum_le_sum (s:=D.points) fun p hp => mul_le_mul_of_nonneg_left (he p) (D.nonneg p hp))

theorem retained_witness (h : 0 < H) (N : ℕ) (hl : loss H N < Z H) {η : ℝ}
    (he : ∀ θ, -η ≤ D.transform θ) :
    Witness N (η + 2 * loss H N / Z H) (D.retained N) := by
  obtain ⟨hb,hu⟩ := D.massN_bounds h N
  have hm := (sub_pos.mpr hl).trans_le hb
  have hd (d : ℕ) (hmem : d ∈ spectrum N) : D.retained N d = D.raw d / D.massN N :=
    if_pos hmem
  refine ⟨fun d => ite_nonneg (div_nonneg (D.raw_nonneg _) hm.le) le_rfl,
    fun d hn => if_neg hn, ?_, fun θ => ?_⟩
  · rw [sum_congr rfl hd, ← sum_div]
    exact div_self hm.ne'
  · rw [re_transform, sum_congr rfl (g:=fun d => D.raw d / D.massN N * cosine d θ)
      (fun d hmem => by rw [hd d hmem])]
    simp only [div_mul_eq_mul_div, ← sum_div]
    let A := ∑ d ∈ spectrum N, D.raw d * cosine d θ
    have hlo : -D.massN N ≤ A := by
      unfold massN A
      rw [← sum_neg_distrib]
      exact sum_le_sum fun d _ => by
        simpa only [cosine, mul_neg_one] using mul_le_mul_of_nonneg_left
          (neg_one_le_cos (2*π*d*θ)) (D.raw_nonneg d)
    have hD : D.massN N * (A / D.massN N) = A := mul_div_cancel₀ _ hm.ne'
    have hv : -1 ≤ A / D.massN N := (le_div_iff₀ hm).mpr (by simpa using hlo)
    have ht := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hu)
    have hz := Z_pos h
    have hq := mul_le_mul_of_nonneg_right (he θ) hz.le
    have hf : D.transform θ * Z H ≤ A + loss H N := D.raw_test h N θ
    change -(η + 2*loss H N / Z H) ≤ A / D.massN N
    apply le_of_mul_le_mul_right _ hz
    rw [neg_mul, add_mul, div_mul_cancel₀ _ hz.ne']
    linarith

end TwoSquares.Window
