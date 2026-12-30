import GroupIntersective.WeylNumbers

/-! Cancel any common factor after transferring the approximation
for the leading coefficient to one for the original frequency. -/
noncomputable section
namespace GroupIntersective.Rice
open Real Polynomial Finset

def Approximable (k : ℕ) (N θ R : ℝ) : Prop :=
  ∃ (q : ℕ) (a : ℤ), 0 < q ∧ IsCoprime a (q:ℤ) ∧
    (q:ℝ) ≤ R ∧ |q*θ-a| ≤ R/N^k

theorem cancel {m : ℕ} (hm : 0 < m) (a : ℤ) (θ : ℝ) :
    ∃ (q : ℕ) (b : ℤ), 0 < q ∧ IsCoprime b (q:ℤ) ∧
      q ≤ m ∧ |q*θ-b| ≤ |m*θ-a| := by
  let r := Rat.divInt a m
  have hdiv : r.den ∣ m := Int.natCast_dvd_natCast.mp (Rat.den_dvd a m)
  have hle := Nat.le_of_dvd hm hdiv
  have hr : (r:ℝ) = a / (m:ℝ) := by rw [show r = _ from rfl,Rat.cast_divInt,Int.cast_natCast]
  have he : (r.den:ℝ)*r = r.num := by
    rw [Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast r.den_pos.ne')]
  have he' : (m:ℝ)*r = a := by rw [hr,mul_div_cancel₀ _ (by positivity)]
  refine ⟨r.den,r.num,r.den_pos,Int.isCoprime_iff_nat_coprime.mpr (by
    rw [Int.natAbs_natCast]; exact r.reduced),hle,?_⟩
  rw [← he,← he',← mul_sub,← mul_sub,abs_mul,abs_mul]
  simp only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r.den),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (abs_nonneg _)

theorem transfer {m P k : ℕ} {b : ℤ} {N θ T R : ℝ}
    (hm : 0 < m) (hb : 0 < b) (hp : 1 ≤ P) (hn : 0 < N) (hnt : N ≤ 2*P)
    (hT : 0 < T) (hT' : T*T ≤ R) (h2 : (2:ℝ)^k ≤ T)
    (hm' : (m:ℝ) ≤ T) (hb' : (b:ℝ) ≤ T) {a : ℤ}
    (herr : |m*(θ*b)-a| ≤ ((P:ℝ)^k/T)⁻¹) : Approximable k N θ R := by
  have hbe := Int.toNat_of_nonneg hb.le
  have hbr : (b.toNat:ℝ) = b := by exact_mod_cast hbe
  have hp' : (0:ℝ) < P := Nat.cast_pos.mpr hp
  obtain ⟨q,c,hq,hc,hqm,herr'⟩ := cancel (show 0 < m*b.toNat by exact Nat.mul_pos hm (by omega)) a θ
  refine ⟨q,c,hq,hc,(Nat.cast_le.mpr hqm).trans ?_,herr'.trans ?_⟩
  · rw [Nat.cast_mul,hbr]
    exact (mul_le_mul hm' hb' (by positivity) hT.le).trans hT'
  · rw [Nat.cast_mul,hbr,mul_assoc,mul_comm (b:ℝ) θ]
    apply herr.trans
    rw [inv_div,div_le_div_iff₀ (by positivity) (by positivity)]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hnt k) hT.le).trans
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h2 hT.le).trans hT')
      (by positivity)

end GroupIntersective.Rice
