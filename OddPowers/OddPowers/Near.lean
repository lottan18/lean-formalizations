import OddPowers.FiniteWeight
import Mathlib.Analysis.Real.Pi.Bounds

/-! Positivity on the short interval at zero, equation (3.7).
Bound each phase directly, and restrict the mass to the smaller
box of side floor(M^(1-δ)). -/
noncomputable section
open Real Finset
namespace OddPowers

variable {k s M n : ℕ} {δ α : ℝ}

def width (s : ℕ) := (s:ℝ) * π * 2
def height (s : ℕ) := (1/2:ℝ)^s * exp (-(s:ℝ)) / 2

lemma width_ge (hs : 1 ≤ s) : 1 ≤ width s := by
  have h1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h1 (by linarith [pi_gt_three])) (by norm_num)

lemma height_pos (s : ℕ) : 0 < height s := by unfold height; positivity

lemma total_le (k : ℕ) {a : Fin s → ℕ} (ha : a ∈ tuples s M) : total k a ≤ s*M^k := by
  have hf (i : Fin s) (_ : i ∈ univ) : (a i + 1)^k ≤ M^k :=
    Nat.pow_le_pow_left (mem_range.mp (Fintype.mem_piFinset.mp ha i)) k
  simpa only [total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using sum_le_sum hf

lemma tuples_mono (hn : n ≤ M) : tuples s n ⊆ tuples s M := by
  intro a ha
  rw [tuples,Fintype.mem_piFinset] at ha ⊢
  exact fun i => range_mono hn (ha i)

lemma wave_near (hα : 0 ≤ α) (hα' : width s * (M:ℝ)^k * α ≤ 1)
    {a : Fin s → ℕ} (ha : a ∈ tuples s M) : 1/2 ≤ wave (total k a) α := by
  unfold wave
  rw [Int.cast_natCast]
  have ht : (total k a:ℝ) ≤ s*(M:ℝ)^k := by exact_mod_cast total_le k ha
  have h : (total k a:ℝ)*π*2*α ≤ 1 := calc
    _ ≤ s*(M:ℝ)^k*π*2*α := by gcongr
    _ = width s * (M:ℝ)^k * α := by unfold width; ring
    _ ≤ 1 := hα'
  apply le_trans _ one_sub_sq_div_two_le_cos
  nlinarith [show 0 ≤ (total k a:ℝ)*π*2*α by positivity]

lemma small_box (hk : 1 ≤ k) (hM : 1 ≤ M) (hd : 0 < δ)
    {a : Fin s → ℕ} (ha : a ∈ tuples s ⌊(M:ℝ)^(1-δ)⌋₊) :
    exp (-(s:ℝ)) ≤ exp (-((M:ℝ)^(δ-k))*total k a) := by
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hM0 := zero_lt_one.trans_le hM1
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hb : (total k a:ℝ) ≤ s * (⌊(M:ℝ)^(1-δ)⌋₊:ℝ)^k := by
    exact_mod_cast total_le k ha
  have hu := Nat.floor_le (by positivity : 0 ≤ (M:ℝ)^(1-δ))
  rw [exp_le_exp,neg_mul,neg_le_neg_iff]
  calc
    _ ≤ (M:ℝ)^(δ-k) * (s * ((M:ℝ)^(1-δ))^k) := by
      refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
      gcongr
    _ = s * (M:ℝ)^(δ-k+(1-δ)*k) := by
      rw [rpow_add hM0,Real.rpow_mul_natCast hM0.le]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (rpow_le_one_of_one_le_of_nonpos hM1 (by nlinarith))

theorem weight_near (hk : 1 ≤ k) (hM : 1 ≤ M) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hα : 0 ≤ α) (hα' : width s * (M:ℝ)^k * α ≤ 1) :
    height s * ((M:ℝ)^(1-δ))^s ≤ transform (weight k s M ((M:ℝ)^(δ-k))) α := by
  let Y := (M:ℝ)^(1-δ)
  let n := ⌊Y⌋₊
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hY : 1 ≤ Y := one_le_rpow hM1 (by linarith)
  have hn : n ≤ M := Nat.floor_le_of_le ((rpow_le_rpow_of_exponent_le hM1
    (show 1-δ ≤ 1 by linarith)).trans_eq (rpow_one _))
  have h₁ : 1 ≤ n := Nat.le_floor (by simpa using hY)
  have h₂ : Y/2 ≤ (n:ℝ) := by
    have hh : 1 ≤ (n:ℝ) := by exact_mod_cast h₁
    have h : Y < (n:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  let f (a : Fin s → ℕ) := exp (-((M:ℝ)^(δ-k))*total k a) * wave (total k a) α
  have h₃ (a : Fin s → ℕ) (ha : a ∈ tuples s M) : 1/2 ≤ wave (total k a) α :=
    wave_near hα hα' ha
  have hf (a : Fin s → ℕ) (ha : a ∈ tuples s M) : 0 ≤ f a :=
    mul_nonneg (exp_pos _).le (le_trans (by norm_num) (h₃ a ha))
  have hg (a : Fin s → ℕ) (ha : a ∈ tuples s n) :
      exp (-(s:ℝ)) * (1/2) ≤ f a :=
    mul_le_mul (small_box hk hM hd ha) (h₃ a (tuples_mono hn ha))
      (by norm_num) (exp_pos _).le
  rw [weight_transform]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (tuples_mono hn)
    (fun a ha _ => hf a ha))
  apply le_trans _ (sum_le_sum hg)
  rw [sum_const,nsmul_eq_mul,tuples,Fintype.card_piFinset_const,card_range,Nat.cast_pow]
  calc
    _ = (Y/2)^s * (exp (-(s:ℝ)) * (1/2)) := by
      unfold Y height
      rw [show (M:ℝ)^(1-δ)/2 = (1/2)*(M:ℝ)^(1-δ) by ring,mul_pow]
      ring
    _ ≤ _ := by gcongr

end OddPowers
