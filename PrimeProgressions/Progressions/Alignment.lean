import Progressions.PET
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Polynomial.Degree.Lemmas
open Polynomial
noncomputable section
namespace Progressions.Alignment

/-! A family in Theorem 1 for which the varying PET directions cannot
be cleared side by side by the scalar argument of Narrow progressions
in the primes, proof of Theorem 13. -/
def polys : Fin 3 → Polynomial ℤ := ![0,X,X^2]
def vecs : Fin 3 → Fin 2 → ℤ := ![![1,1], ![1,2], ![1,1]]
def P := vectorFamily polys vecs

theorem eligible : Vanishes P ∧ generalPosition P := by
  have hc : (2 : Polynomial ℤ).degree = 0 := by
    simpa using degree_C (show (2:ℤ) ≠ 0 by decide)
  have hd : (X - X ^ 2 : Polynomial ℤ).degree = 2 := by
    rw [degree_sub_eq_right_of_degree_lt] <;> simp
  have hd' : (X * 2 - X ^ 2 : Polynomial ℤ).degree = 2 := by
    rw [degree_sub_eq_right_of_degree_lt] <;> norm_num [degree_mul,hc]
  have he : (X^2 - X : Polynomial ℤ).degree = 2 := by rw [← neg_sub,degree_neg,hd]
  have he' : (X^2 - X * 2 : Polynomial ℤ).degree = 2 := by rw [← neg_sub,degree_neg,hd']
  constructor
  · intro a i
    fin_cases a <;> simp [P,vectorFamily,polys]
  intro a b _ i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [P,vectorFamily,polys,vecs,hd,hd',he,he',degree_mul,hc]

open PET
def slope (W : ℕ) (u v : ℤ) (i : Fin 2) : ℤ :=
  MvPolynomial.eval (fun a : ℕ => if a = 0 then u else v)
    (((double 0 (initial P W) 2 id (1,true) -
      double 0 (initial P W) 2 id (0,false)) i).coeff 1)

theorem compute (W : ℕ) (u v : ℤ) (i : Fin 2) :
    slope W u v i = vecs 1 i + 2 * W * (u-v) := by
  have hx (a : ℤ) : divX (X * C a) = C a := by
    rw [mul_comm,divX_C_mul]
    have hh : divX (X : Polynomial ℤ) = 1 := by
      simpa using (divX_X_pow (R:=ℤ) (n:=1))
    rw [hh,mul_one]
  change MvPolynomial.eval _ (((double 0 (initial P W) 2 id (1,true) -
    double 0 (initial P W) 2 id (0,false)) i).coeff 1) = _
  simp only [double,id_eq,Bool.false_eq_true,if_false,if_true,Pi.sub_apply,PET.shift,
    coeff_sub,taylor_coeff_one,PET.initial,P,vectorFamily]
  have hvec : vecs 2 i = 1 := by fin_cases i <;> rfl
  have hl : rescale W (polys 1 * C (vecs 1 i)) = C (vecs 1 i) * X := by
    change rescale W (X * C (vecs 1 i)) = _
    rw [rescale,hx,C_comp]
  rw [hl]
  simp [polys,hvec,rescale,divX_X_pow,derivative_mul]
  ring

/-- Even for two independent blocks, if the gaps are different there
is no common nonzero translation of this side by scalar shifts. -/
theorem no_common_multiple {W : ℕ} (hw : 0 < W) {u v u' v' : ℤ}
    (hd : u-v ≠ u'-v') {a b : ℤ}
    (he : ∀ i, a * slope W u v i = b * slope W u' v' i) : a = 0 ∧ b = 0 := by
  have h0 := he 0
  have h1 := he 1
  norm_num [compute,vecs] at h0 h1
  have hab : a = b := by linear_combination h1 - h0
  subst b
  have hz : a * (2 * (W:ℤ) * ((u - v) - (u' - v'))) = 0 := by linear_combination h0
  have ha := (mul_eq_zero.mp hz).resolve_right (mul_ne_zero (by positivity) (sub_ne_zero.mpr hd))
  exact ⟨ha,ha⟩

theorem no_short_common_multiple {W H M N : ℕ} (hw : 0 < W)
    (hN : 2 * M * (2 + 2 * W * H) < N) {u v u' v' : ℤ}
    (hu : |u-v| ≤ H) (hu' : |u'-v'| ≤ H) (hd : u-v ≠ u'-v')
    {a b : ℤ} (ha : |a| ≤ M) (hb : |b| ≤ M)
    (he : ∀ i, ((a * slope W u v i : ℤ) : ZMod N) = ((b * slope W u' v' i : ℤ) : ZMod N)) :
    a = 0 ∧ b = 0 := by
  apply no_common_multiple hw hd
  intro i
  have h (c t z : ℤ) (hc : |c| ≤ M) (ht : |t-z| ≤ H) :
      |c * slope W t z i| ≤ (M:ℤ) * (2 + 2 * W * H) := by
    rw [abs_mul,compute]
    apply mul_le_mul hc _ (abs_nonneg _) (by positivity)
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ 2 * W by positivity)]
    exact add_le_add (by fin_cases i <;> norm_num [vecs]) (mul_le_mul_of_nonneg_left ht (by positivity))
  have hn : 2 * (M:ℤ) * (2 + 2 * W * H) < N := by exact_mod_cast hN
  have hlt : |b * slope W u' v' i - a * slope W u v i| < N := by
    apply (abs_sub _ _).trans_lt
    linarith [h b u' v' hb hu',h a u v ha hu]
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (he i)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by
    rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg N)]
    exact hlt))).symm
end Progressions.Alignment
