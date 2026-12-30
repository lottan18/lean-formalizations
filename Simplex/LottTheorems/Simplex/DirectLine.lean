import LottTheorems.Simplex.DirectRun

/-! The log-determinants between two fixed ranks are bounded by a chord
plus a uniform error. The areas of the three chords give the two exponents. -/
namespace LottTheorems.Simplex
open Finset SimplexDensity.LatticeGeometry Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

def directLine (a b : ℕ) (A B : ℝ) (i : ℕ) : ℝ :=
  (((b:ℝ)-i)*A + ((i:ℝ)-a)*B) / ((b:ℝ)-a)

theorem directLine_left {a b : ℕ} (hab : a < b) (A B : ℝ) :
    directLine a b A B a = A := by
  have hp : 0 < (b:ℝ)-a := sub_pos.mpr (Nat.cast_lt.mpr hab)
  unfold directLine
  field_simp
  ring

theorem directLine_right {a b : ℕ} (hab : a < b) (A B : ℝ) :
    directLine a b A B b = B := by
  have hp : 0 < (b:ℝ)-a := sub_pos.mpr (Nat.cast_lt.mpr hab)
  unfold directLine
  field_simp
  ring

theorem directLine_nonneg {a b i : ℕ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hi : a ≤ i) (hj : i ≤ b) : 0 ≤ directLine a b A B i :=
  div_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) ha)
    (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi)) hb))
    (sub_nonneg.mpr (Nat.cast_le.mpr (hi.trans hj)))

theorem direct_line_bound {a b n : ℕ} {A B : ℝ} {F : ℕ → DirectLattice n}
    (hab : a < b) (hbn : b ≤ n) (hF : DirectRun a b F)
    (ha : Real.log (latticeDet (F a)) ≤ A) (hb : Real.log (latticeDet (F b)) ≤ B)
    {i : ℕ} (hi : a ≤ i) (hj : i ≤ b) :
    Real.log (latticeDet (F i)) ≤ (n:ℝ)^2 + directLine a b A B i := by
  let f (k : ℕ) := Real.log (latticeDet (F k)) + (k:ℝ)^2 - directLine a b A B k
  have hmid (k : ℕ) (hk : a ≤ k) (hk' : k+2 ≤ b) :
      2*f (k+1) < f k + f (k+2) := by
    have h := Real.log_le_log (pow_pos (latticeDet_pos _) 2) (hF.2.2 k hk hk')
    rw [Real.log_pow,Real.log_mul (mul_pos (by norm_num) (latticeDet_pos _)).ne'
        (latticeDet_pos _).ne',Real.log_mul (by norm_num) (latticeDet_pos _).ne'] at h
    have he : 2*directLine a b A B (k+1) = directLine a b A B k + directLine a b A B (k+2) := by
      unfold directLine
      push_cast
      ring
    dsimp only [f]
    push_cast at h ⊢
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨k,hk,hmax⟩ := exists_max_image (Icc a b) f ⟨i,mem_Icc.mpr ⟨hi,hj⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hk
  have hk' : f k ≤ (n:ℝ)^2 := by
    rcases h₁.eq_or_lt with h | h
    · rw [← h]
      unfold f
      rw [directLine_left hab]
      linarith [pow_le_pow_left₀ (Nat.cast_nonneg a : (0:ℝ) ≤ a)
        (Nat.cast_le.mpr (hab.le.trans hbn)) 2]
    rcases h₂.eq_or_lt with h' | h'
    · rw [h']
      unfold f
      rw [directLine_right hab]
      linarith [pow_le_pow_left₀ (Nat.cast_nonneg b : (0:ℝ) ≤ b) (Nat.cast_le.mpr hbn) 2]
    have hh := hmid (k-1) (by omega) (by omega)
    rw [show k-1+1=k by omega,show k-1+2=k+1 by omega] at hh
    linarith [hmax (k-1) (mem_Icc.mpr (by omega)),hmax (k+1) (mem_Icc.mpr (by omega))]
  have hfin := (hmax i (mem_Icc.mpr ⟨hi,hj⟩)).trans hk'
  dsimp only [f] at hfin
  linarith [sq_nonneg (i:ℝ)]

theorem directLine_sum {a b : ℕ} (hab : a < b) (A B : ℝ) :
    2 * (∑ i ∈ range (b-a), directLine a b A B (a+i)) =
      ((b:ℝ)-a)*(A+B)+A-B := by
  let f (i : ℕ) := directLine a b A B (a+i)
  have he (i) (hi : i ∈ range (b-a)) :
      f i + f (b-a-1-i) = A+B+(A-B)/((b:ℝ)-a) := by
    have h := mem_range.mp hi
    have hp : 0 < (b:ℝ)-a := sub_pos.mpr (Nat.cast_lt.mpr hab)
    unfold f directLine
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega : i ≤ b-a-1),
      Nat.cast_sub (by omega : 1 ≤ b-a),Nat.cast_sub hab.le]
    push_cast
    field_simp
    ring
  have hf := Finset.sum_range_reflect f (b-a)
  change 2 * (∑ i ∈ range (b-a), f i) = _
  calc
    _ = ∑ i ∈ range (b-a), (f i + f (b-a-1-i)) := by
      rw [sum_add_distrib,hf,two_mul]
    _ = ∑ _i ∈ range (b-a), (A+B+(A-B)/((b:ℝ)-a)) := sum_congr rfl he
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hab.le]
      have hp : 0 < (b:ℝ)-a := sub_pos.mpr (Nat.cast_lt.mpr hab)
      field_simp
      ring

def directProfile (r s n : ℕ) (A B : ℝ) (i : ℕ) : ℝ :=
  if i < r then directLine 0 r 0 A i
  else if i < s then directLine r s A B i
  else directLine s n B 0 i

theorem directProfile_sum {r s n : ℕ} (hr : 0 < r) (hs : r < s) (hn : s < n) (A B : ℝ) :
    2 * (∑ i ∈ range n, directProfile r s n A B i) = (s:ℝ)*A + ((n:ℝ)-r)*B := by
  let f := directProfile r s n A B
  have he : ∑ i ∈ range n, f i = (∑ i ∈ range r, f i) +
      (∑ i ∈ range (s-r), f (r+i)) + (∑ i ∈ range (n-s), f (s+i)) := by
    rw [← sum_range_add, Nat.add_sub_of_le hs.le, ← sum_range_add,Nat.add_sub_of_le hn.le]
  have h1 : ∑ i ∈ range r, f i = ∑ i ∈ range (r-0), directLine 0 r 0 A (0+i) := by
    simp only [Nat.sub_zero,zero_add]
    exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
  have h2 : ∑ i ∈ range (s-r), f (r+i) = ∑ i ∈ range (s-r), directLine r s A B (r+i) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show f (r+i) = _ from rfl]
    unfold f directProfile
    rw [if_neg (by omega),if_pos (by omega)]
  have h3 : ∑ i ∈ range (n-s), f (s+i) = ∑ i ∈ range (n-s), directLine s n B 0 (s+i) := by
    apply sum_congr rfl
    intro i _
    unfold f directProfile
    rw [if_neg (by omega),if_neg (by omega)]
  rw [he,h1,h2,h3,mul_add,mul_add,directLine_sum hr,directLine_sum hs,directLine_sum hn]
  push_cast
  ring

end
end LottTheorems.Simplex
