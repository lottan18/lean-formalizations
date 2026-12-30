import Progressions.TwinDyadic

/-! The finite bad-prime exponential moment. The one exceptional divisor
`c` may be any nonzero coefficient, or a product of selected coefficients
for a family of differences. The estimate also covers points where a
polynomial vanishes over the integers. -/

open Finset Real PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BadPrime
open PrimeBounds

open MvPolynomial PrimeLattice.BoxDuals
variable {n k D C H w : ℕ} {Z : ℝ} {S : Finset ℕ} {c : ℤ}

def dividing (S : Finset ℕ) (v : ℤ) := S.filter fun p : ℕ => (p:ℤ) ∣ v
def good (S : Finset ℕ) (c : ℤ) := S.filter fun p : ℕ => ¬(p:ℤ) ∣ c
def loss (k : ℕ) (S : Finset ℕ) (v : ℤ) :=
  exp ((k:ℝ) * mass (dividing S v)) - 1

def correction (k C w : ℕ) := exp ((k:ℝ) * ((C:ℝ) * log 4 / log w))

theorem loss_nonneg (k : ℕ) (S : Finset ℕ) (v : ℤ) : 0 ≤ loss k S v :=
  sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (mass_nonneg _)))

theorem loss_mono {E F : Finset ℕ} (k : ℕ) (h : E ⊆ F) :
    exp ((k:ℝ)*mass E) - 1 ≤ exp ((k:ℝ)*mass F) - 1 := by
  apply sub_le_sub_right (Real.exp_le_exp.mpr _)
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg h
    (fun p _ _ => by positivity)) (Nat.cast_nonneg _)

theorem split_dividing (S : Finset ℕ) (c v : ℤ) :
    mass (dividing S v) =
      mass (dividing (dividing S v) c) + mass (dividing (good S c) v) := by
  have he : dividing (good S c) v = good (dividing S v) c := by
    ext p
    simp only [dividing,good,mem_filter]
    tauto
  rw [he]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem pointwise (k : ℕ) (hw : 1 < w) (hc : c ≠ 0)
    (hb : c.natAbs ≤ (primorial w)^C) (hs : ∀ p ∈ S, p.Prime ∧ w < p) (v : ℤ) :
    loss k S v ≤ correction k C w - 1 +
      correction k C w * ∑ p ∈ good S c, weight k p * hit p v := by
  have hx := exceptional (S := dividing (dividing S v) c) hw hc hb (fun p hp => by
    obtain ⟨hp,hpc⟩ := mem_filter.mp hp
    obtain ⟨hpr,hw'⟩ := hs p (mem_filter.mp hp).1
    exact ⟨hpr,hw',hpc⟩)
  have hy := exp_majorant (S := dividing (good S c) v) k (fun p hp =>
    (hs p (mem_filter.mp (mem_filter.mp hp).1).1).1)
  have he : ∑ p ∈ dividing (good S c) v, weight k p =
      ∑ p ∈ good S c, weight k p * hit p v := by
    simp only [dividing,sum_filter,hit,mul_ite,mul_one,mul_zero]
  rw [he] at hy
  rw [loss,split_dividing S c,mul_add,Real.exp_add]
  have hc' : 0 < correction k C w := Real.exp_pos _
  have ha : exp ((k:ℝ)*mass (dividing (dividing S v) c)) ≤ correction k C w :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
  apply le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le) _)
  linarith [mul_le_mul_of_nonneg_left hy hc'.le]

theorem average_mul_sum {X : Type*} [Fintype X] (S : Finset ℕ) (w : ℕ → ℝ) (F : ℕ → X → ℝ) :
    average (fun x => ∑ p ∈ S, w p * F p x) = ∑ p ∈ S, w p * average (F p) := by
  unfold average
  rw [sum_comm,sum_div]
  exact sum_congr rfl fun p _ => by rw [← mul_sum,mul_div_assoc]

theorem average_affine {X : Type*} [Fintype X] [Nonempty X] (a b : ℝ) (F : X → ℝ) :
    average (fun x => a + b * F x) = a + b * average F := by
  rw [← average_const_mul]
  have he : average (fun x => a + b * F x) =
      average (fun _ : X => a) + average (fun x => b * F x) := by
    rw [average,sum_add_distrib,add_div]; rfl
  rw [he,average_const]

def estimate (n D k C w : ℕ) (Y : ℝ) :=
  correction k C w - 1 + correction k C w *
    (((2:ℝ)^n * D) * (tail k w + 2 * factor k * Y))

theorem good_average (hk : 0 < k) (hz : 2 ≤ Z)
    (hs : ∀ p ∈ S, p.Prime ∧ w < p ∧ (p:ℝ) ≤ Z)
    {M : Fin n → ℕ} (hH : 0 < H) (hM : ∀ j, H ≤ M j) (a : Fin n → ℤ)
    (Q : MvPolynomial (Fin n) ℤ) (hD : Q.totalDegree ≤ D)
    (hq : ∀ p ∈ S, ¬(p:ℤ) ∣ c → reduction p Q ≠ 0) :
    average (fun x : Values M => ∑ p ∈ good S c, weight k p * hit p (eval (point a x) Q)) ≤
      ((2:ℝ)^n * D) * (tail k w + 2 * factor k * ((log Z)^k / H)) := by
  rw [average_mul_sum (good S c) (weight k) (fun p (x : Values M) => hit p (eval (point a x) Q))]
  exact good_average_dyadic hk hz hs hH hM a Q hD hq

theorem moment (hk : 0 < k) (hw : 1 < w) (hz : 2 ≤ Z)
    (hs : ∀ p ∈ S, p.Prime ∧ w < p ∧ (p:ℝ) ≤ Z)
    {M : Fin n → ℕ} (hH : 0 < H) (hM : ∀ j, H ≤ M j) (a : Fin n → ℤ)
    (Q : MvPolynomial (Fin n) ℤ) (hD : Q.totalDegree ≤ D)
    (hc : c ≠ 0) (hb : c.natAbs ≤ (primorial w)^C)
    (hq : ∀ p ∈ S, ¬(p:ℤ) ∣ c → reduction p Q ≠ 0) :
    average (fun x : Values M => loss k S (eval (point a x) Q)) ≤
      estimate n D k C w ((log Z)^k / H) := by
  let : Nonempty (Values M) := ⟨fun j => ⟨0,hH.trans_le (hM j)⟩⟩
  have he := fun p hp => And.intro (hs p hp).1 (hs p hp).2.1
  apply (average_mono (fun x : Values M => pointwise k hw hc hb he (eval (point a x) Q))).trans
  rw [average_affine]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (good_average hk hz hs hH hM a Q hD hq) (Real.exp_pos _).le) _

theorem moment_of_coeff (hk : 0 < k) (hw : 1 < w) (hz : 2 ≤ Z)
    (hs : ∀ p ∈ S, p.Prime ∧ w < p ∧ (p:ℝ) ≤ Z)
    {M : Fin n → ℕ} (hH : 0 < H) (hM : ∀ j, H ≤ M j) (a : Fin n → ℤ)
    (Q : MvPolynomial (Fin n) ℤ) (hD : Q.totalDegree ≤ D)
    (r : Fin n →₀ ℕ) (hc : coeff r Q ≠ 0) (hb : (coeff r Q).natAbs ≤ (primorial w)^C) :
    average (fun x : Values M => loss k S (eval (point a x) Q)) ≤
      estimate n D k C w ((log Z)^k / H) :=
  moment hk hw hz hs hH hM a Q hD hc hb (fun _ _ => reduction_ne)

end Progressions.BadPrime

