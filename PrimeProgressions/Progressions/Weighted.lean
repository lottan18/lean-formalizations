import Progressions.Approximation
/-! The weight returns only through a second moment. -/
open Finset
noncomputable section
namespace Progressions.Repair
open Model
variable {d N : ℕ} [NeZero N]
local notation "G" => Box d N

variable {F : Set (Box d N → ℝ)} {D P nu : Box d N → ℝ} {K : ℕ} {a C γ : ℝ}

theorem weighted_square (hP : controlled F K C P) (hc : 1 ≤ C)
    (hγ : 0 ≤ γ) (he : closeTest a D P)
    (hf : small (fun x => nu x - 1) F (K+K) γ)
    (hm : small (fun x => (nu x - 1)*D x) F K γ)
    (hd : |bias nu (fun x => D x * D x)| ≤ γ) :
    mass (fun x => (nu x+1)*(D x - P x)^2) ≤ 12*a + (C+1)^2*γ := by
  have hp := (hP.mul hP (by linarith)) _ _ hγ hf
  have hdp := hP _ _ hγ hm
  have iden (x : G) : (nu x+1)*(D x - P x)^2 =
      2*(D x - P x)^2 + (nu x-1)*(D x*D x) -
        2*((nu x-1)*D x*P x) + (nu x-1)*(P x*P x) := by ring
  simp_rw [iden,mass_add,mass_sub,mass_add,mass_smul]
  unfold pair at hp hdp
  unfold bias corr at hd
  linarith [he.2,(abs_le.mp hp).2,(abs_le.mp hd).2,(abs_le.mp hdp).1]

theorem weighted_error {z : ℝ} (hz : 0 < z) (hn : ∀ x, 0 ≤ nu x)
    (hm : mass nu ≤ 2)
    (he : mass (fun x => (nu x+1)*(D x - P x)^2) ≤ 13*z^2) :
    mass (fun x => (nu x+1)*|D x - P x|) ≤ 8*z := by
  have h (x : G) : 2*z*((nu x+1)*|D x - P x|) ≤
      (nu x+1)*(D x - P x)^2 + z^2*(nu x+1) := by
    have hh := mul_nonneg (show 0 ≤ nu x+1 by linarith [hn x])
      (sq_nonneg (|D x - P x| - z))
    rw [sub_sq,sq_abs] at hh
    linarith
  have hs := mass_mono h
  rw [mass_smul,mass_add,mass_smul,mass_add,mass_const] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 2*z by positivity)
  linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg z)]

omit [NeZero N] in
theorem prod_diff {k : ℕ} (d p : Fin k → ℝ) (hd : ∀ i, |d i| ≤ 1) (hp : ∀ i, |p i| ≤ 2) :
    |(∏ i, d i) - ∏ i, p i| ≤ 2^k * ∑ i, |d i-p i| := by
  induction k with
  | zero => simp
  | succ k ih =>
    let D := ∏ i : Fin k, d i.succ
    let P := ∏ i : Fin k, p i.succ
    let S := ∑ i : Fin k, |d i.succ - p i.succ|
    have hD : |D| ≤ 1 := by
      unfold D
      rw [Finset.abs_prod]
      exact prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hd i.succ)
    have hI : |D-P| ≤ 2^k * S := ih _ _ (fun i => hd i.succ) (fun i => hp i.succ)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.sum_univ_succ]
    change |d 0 * D - p 0 * P| ≤ 2^(k+1)*(|d 0 - p 0| + S)
    rw [show d 0 * D - p 0 * P = (d 0 - p 0)*D + p 0*(D-P) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add (mul_le_of_le_one_right (abs_nonneg _) hD)
      (mul_le_mul (hp 0) hI (abs_nonneg _) (by norm_num))).trans
    have ht := mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k+1)) (abs_nonneg (d 0 - p 0))
    rw [pow_succ] at *
    linarith

theorem weighted_product {k : ℕ} (D P : Fin k → G → ℝ)
    (hn : ∀ x, 0 ≤ nu x) (hd : ∀ i, unit (D i)) (hp : ∀ i x, |P i x| ≤ 2)
    (he : ∀ i, mass (fun x => (nu x+1)*|D i x - P i x|) ≤ a) :
    |bias nu (fun x => ∏ i, D i x) - bias nu (fun x => ∏ i, P i x)| ≤
      2^k * k * a := by
  have h (x : G) : |(nu x-1)*(∏ i, D i x) - (nu x-1)*(∏ i, P i x)| ≤
      2^k * ∑ i, (nu x+1)*|D i x - P i x| := by
    rw [← mul_sub,abs_mul,← mul_sum,mul_left_comm]
    have hu : |nu x-1| ≤ nu x+1 := (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hn x),abs_one])
    exact mul_le_mul hu (prod_diff _ _ (fun i => hd i x) (fun i => hp i x))
      (abs_nonneg _) (by linarith [hn x])
  unfold bias corr
  rw [← mass_sub,Dual.mass_eq_average]
  apply (PrimeLattice.BoxDuals.abs_average_le_average_abs _).trans
  rw [← Dual.mass_eq_average]
  apply (mass_mono h).trans
  rw [mass_smul,mass_sum (f:=fun i x => (nu x+1)*|D i x-P i x|),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using sum_le_sum (s:=univ) (fun i _ => he i)

end Progressions.Repair
