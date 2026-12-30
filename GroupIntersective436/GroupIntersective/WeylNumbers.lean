import GroupIntersective.Rice
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Dirichlet approximation and the numerical argument in Lemma 8.2. -/
noncomputable section
open Real
namespace GroupIntersective

theorem dirichlet {Q : ℝ} (hQ : 1 ≤ Q) (θ : ℝ) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ (q:ℝ) ≤ Q ∧ IsCoprime a (q:ℤ) ∧
      |θ - a/(q:ℝ)| < ((q:ℝ)^2)⁻¹ ∧ |q*θ - a| ≤ Q⁻¹ := by
  have hQ0 : 0 < Q := by linarith
  obtain ⟨r,happrox,hr⟩ := Real.exists_rat_abs_sub_le_and_den_le θ
    (n:=⌊Q⌋₊) ((Nat.le_floor_iff hQ0.le).mpr (by simpa using hQ))
  rw [Rat.cast_def] at happrox
  have hc : IsCoprime r.num (r.den:ℤ) := Int.isCoprime_iff_nat_coprime.mpr
    (by rw [Int.natAbs_natCast]; exact r.reduced)
  have hq := (Nat.le_floor_iff hQ0.le).mp hr
  have hq0 : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have ht := happrox.trans_lt (one_div_lt_one_div_of_lt (mul_pos hQ0 hq0)
    (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one Q) hq0))
  refine ⟨r.den,r.num,r.den_pos,hq,hc,?_,?_⟩
  · rw [← one_div,sq]
    exact ht.trans_le (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hq hq0.le))
  · rw [← div_div,one_div,lt_div_iff₀ hq0] at ht
    nth_rw 2 [← abs_of_pos hq0] at ht
    rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hq0.ne',mul_comm] at ht
    exact ht.le

def dirichletLevel (k K : ℕ) (E T δ N Z : ℝ) := (δ/(4*E*T))^K * (N/Z)^k

private theorem level_lower {k K : ℕ} {E T δ N Z : ℝ} (hk : 2 ≤ k) (hK : 0 < K)
    (hE : 0 < E) (hT : 0 < T) (hN : 0 < N) (hZ : 0 < Z)
    (hbig : (2:ℝ)^K ≤ N/Z) (hδ : 2*E*T * (Z/N)^((K:ℝ)⁻¹) ≤ δ) :
    1 ≤ dirichletLevel k K E T δ N Z := by
  have hh : (1/2:ℝ)*(Z/N)^((K:ℝ)⁻¹) ≤ δ/(4*E*T) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hx : 1 ≤ N/Z := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hbig
  calc
    1 ≤ (1/2:ℝ)^K * (N/Z) := by rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,
      le_div_iff₀ (by positivity),one_mul]; exact hbig
    _ = ((1/2:ℝ)*(Z/N)^((K:ℝ)⁻¹))^K * (N/Z)^2 := by
      rw [mul_pow,Real.rpow_inv_natCast_pow (by positivity) hK.ne']
      field_simp
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hh K)
      (pow_le_pow_right₀ hx hk) (by positivity) (by positivity)

theorem invert_weyl {k K : ℕ} {E T H δ N Z θ : ℝ} (hk : 2 ≤ k) (hK : 0 < K)
    (hE : 0 < E) (hT : 0 < T) (hET : 1 ≤ E*T) (hH : 0 ≤ H)
    (hN : 2 ≤ N) (hZ : 2 ≤ Z) (hbig : (2:ℝ)^K ≤ N/Z)
    (hl : 2*E * (H + T*(Z/N)^((K:ℝ)⁻¹)) ≤ δ) (hu : δ ≤ 1)
    (hw : ∀ (a : ℤ) (q : ℕ), 0 < q → (q:ℝ) ≤ N^k → IsCoprime a (q:ℤ) →
      |θ - a/(q:ℝ)| < ((q:ℝ)^2)⁻¹ →
      δ ≤ E * (H + T * (((q:ℝ)⁻¹)^((K:ℝ)⁻¹) + (Z/N)^((K:ℝ)⁻¹) +
        (q * Z^k/N^k)^((K:ℝ)⁻¹)))) :
    ∃ (q : ℕ) (a : ℤ), 0 < q ∧ IsCoprime a (q:ℤ) ∧
      (q:ℝ) ≤ (4*E*T/δ)^K ∧ |q*θ - a| ≤ (4*E*T/δ)^K * (Z/N)^k := by
  have hN0 : 0 < N := by linarith
  have hZ0 : 0 < Z := by linarith
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hl
  let Q := dirichletLevel k K E T δ N Z
  have hQ : 1 ≤ Q := level_lower hk hK hE hT hN0 hZ0 hbig (by nlinarith)
  have hQN : Q ≤ N^k := by
    have ht : δ/(4*E*T) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hle : N/Z ≤ N := div_le_self hN0.le (by linarith)
    exact (mul_le_of_le_one_left (pow_nonneg (div_nonneg hN0.le hZ0.le) k)
      (pow_le_one₀ (by positivity) ht)).trans (pow_le_pow_left₀ (by positivity) hle _)
  obtain ⟨q,a,hq,hqQ,ha,hθ,hclose⟩ := dirichlet hQ θ
  refine ⟨q,a,hq,ha,?_,?_⟩
  · have ht := hw a q hq (hqQ.trans hQN) ha hθ
    have hright : (q * Z^k/N^k)^((K:ℝ)⁻¹) ≤ δ/(4*E*T) := by
      apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity)).mpr
      rw [Real.rpow_natCast,div_le_iff₀ (by positivity)]
      unfold Q dirichletLevel at hqQ
      rwa [div_pow N Z,← mul_div_assoc,le_div_iff₀ (by positivity)] at hqQ
    have hr := (le_div_iff₀ (by positivity : 0 < 4*E*T)).mp hright
    have hleft : δ/(4*E*T) ≤ ((q:ℝ)⁻¹)^((K:ℝ)⁻¹) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have he := (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
      (by positivity)).mp hleft
    rw [Real.rpow_natCast] at he
    exact (inv_le_inv₀ (by positivity) (by positivity)).mp (by
      rw [← inv_pow,inv_div]; exact he)
  · apply hclose.trans_eq
    unfold Q
    rw [dirichletLevel,mul_inv,← inv_pow,← inv_pow,inv_div,inv_div]

end GroupIntersective
