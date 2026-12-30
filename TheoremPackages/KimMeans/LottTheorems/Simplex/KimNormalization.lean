import LottTheorems.Simplex.KimBlocks
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Kim, Lemma 10 and §5. The quotient of rotation volumes must be
divided by two because flags carry no orientation. We keep that two
visible until the cancellation V(1) = 2. -/
noncomputable section
namespace LottTheorems.Simplex
open SimplexDensity.LatticeCount Finset

def kimTau (m : ℕ) : ℝ := (m:ℝ)⁻¹ * ∏ i ∈ Icc 2 m, (kimZeta i)⁻¹
def kimSO (m : ℕ) : ℝ := ∏ i ∈ Icc 2 m, (i:ℝ) * kimUnitBallVolume i
def kimFactor (i : ℕ) : ℝ := (i:ℝ) * kimUnitBallVolume i / kimZeta i
def kimProduct (m : ℕ) : ℝ := ∏ i ∈ Icc 1 m, kimFactor i

theorem kimZeta_pos {i : ℕ} (hi : 0 < i) : 0 < kimZeta i :=
  zero_lt_one.trans_le (one_le_kimZeta hi)

theorem kimProduct_pos (m : ℕ) : 0 < kimProduct m := by
  apply prod_pos
  intro i hi
  have hp := (mem_Icc.mp hi).1
  exact div_pos (mul_pos (by positivity) (kimUnitBallVolume_pos i)) (kimZeta_pos hp)

theorem kimProduct_succ (m : ℕ) :
    kimProduct (m+1) = kimProduct m * kimFactor (m+1) :=
  Finset.prod_Icc_succ_top (by omega) _

theorem kimUnitBallVolume_one : kimUnitBallVolume 1 = 2 := by
  rw [kimUnitBallVolume, Nat.cast_one, add_comm, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  have := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

theorem kimProduct_tau {n : ℕ} (hn : 0 < n) :
    kimProduct n = 2 * n * kimTau n * kimSO n := by
  have he : Icc 1 n = insert 1 (Icc 2 n) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  have h1 : kimFactor 1 = 2 := by simp [kimFactor, kimUnitBallVolume_one, kimZeta_one]
  rw [kimProduct, he, prod_insert (by simp), h1, kimTau, kimSO]
  simp only [kimFactor,div_eq_mul_inv,prod_mul_distrib]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

def kimRankRatio (n r : ℕ) : ℝ :=
  (n.choose r:ℝ) * ∏ i ∈ Icc 1 r,
    (kimUnitBallVolume (n-i+1) * kimZeta i) / (kimUnitBallVolume i * kimZeta (n-i+1))

set_option maxHeartbeats 550000 in
theorem kimRankRatio_mul {n r : ℕ} (hr : r ≤ n) :
    kimRankRatio n r * kimProduct r * kimProduct (n-r) = kimProduct n := by
  induction r with
  | zero => simp [kimRankRatio,kimProduct]
  | succ r ih =>
    have hr' : 0 < n-r := by omega
    have hn := kimZeta_pos hr'
    have hi := kimZeta_pos (Nat.succ_pos r)
    have hv := kimUnitBallVolume_pos (r+1)
    have hu := kimUnitBallVolume_pos (n-r)
    have he : kimRankRatio n (r+1) * kimFactor (r+1) =
        kimRankRatio n r * kimFactor (n-r) := by
      have hc : (n.choose (r+1):ℝ) * ((r+1:ℕ):ℝ) = (n.choose r:ℝ) * ((n-r:ℕ):ℝ) :=
        by exact_mod_cast Nat.choose_succ_right_eq n r
      rw [kimRankRatio,prod_Icc_succ_top (by omega),show n-(r+1)+1 = n-r by omega,
        kimRankRatio,kimFactor,kimFactor]
      calc
        _ = ((n.choose (r+1):ℝ) * ((r+1:ℕ):ℝ)) *
            (∏ i ∈ Icc 1 r, (kimUnitBallVolume (n-i+1) * kimZeta i) /
              (kimUnitBallVolume i * kimZeta (n-i+1))) *
            kimUnitBallVolume (n-r) / kimZeta (n-r) := by field_simp
        _ = _ := by rw [hc]; ring
    have hp : kimProduct (n-r) = kimProduct (n-(r+1)) * kimFactor (n-r) := by
      have hx := kimProduct_succ (n-(r+1))
      rwa [show n-(r+1)+1 = n-r by omega] at hx
    rw [kimProduct_succ]
    calc
      _ = kimRankRatio n (r+1) * kimFactor (r+1) * kimProduct r *
          kimProduct (n-(r+1)) := by ring
      _ = kimRankRatio n r * kimProduct r * kimProduct (n-r) := by rw [he,hp];ring
      _ = _ := ih (by omega)

theorem kimRankRatio_eq {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    kimProduct n / (kimProduct r * kimProduct (n-r)) =
      n * kimLatticeCoefficient n r := by
  rw [div_eq_iff (mul_pos (kimProduct_pos r) (kimProduct_pos _)).ne']
  calc
    _ = kimRankRatio n r * kimProduct r * kimProduct (n-r) := (kimRankRatio_mul hr).symm
    _ = _ := by
      unfold kimRankRatio kimLatticeCoefficient
      have h : (n:ℝ) ≠ 0 := by positivity
      field_simp

theorem kimTau_pos {m : ℕ} (hm : 0 < m) : 0 < kimTau m := by
  refine mul_pos (by positivity) (prod_pos fun i hi => inv_pos.mpr (kimZeta_pos ?_))
  exact lt_of_lt_of_le (by decide) (mem_Icc.mp hi).1

theorem kimSO_pos (m : ℕ) : 0 < kimSO m := by
  apply prod_pos
  intro i hi
  have hp : 0 < i := lt_of_lt_of_le (by decide) (mem_Icc.mp hi).1
  exact mul_pos (by positivity) (kimUnitBallVolume_pos _)

/-- Multiply Kim's Lemma 10 factor by the volume of the unoriented
Grassmannian, obtaining exactly the density constant used in §5. -/
theorem kim_angular_factor {n r : ℕ} (hr : 0 < r) (hn : r < n) :
    (n:ℝ) / ((r:ℝ)*((n-r:ℕ):ℝ)) * (kimTau n / (kimTau r * kimTau (n-r))) *
      (1/2) * (kimSO n / (kimSO r * kimSO (n-r))) =
    n * kimLatticeCoefficient n r := by
  have hm : 0 < n-r := Nat.sub_pos_of_lt hn
  have hn' := hr.trans hn
  rw [← kimRankRatio_eq hn' hn.le, kimProduct_tau hn', kimProduct_tau hr, kimProduct_tau hm]
  have := kimTau_pos hr
  have := kimTau_pos hm
  have := kimSO_pos r
  have := kimSO_pos (n-r)
  field_simp

end LottTheorems.Simplex
end
