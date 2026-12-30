import SimplexDensity.Geometry

/-!
# Finite counting forms

All sums are finite. Restricting the ambient support to a finite box is
equivalent to the manuscript's sums of finitely supported functions on `ℤ^d`.
-/

noncomputable section
open scoped BigOperators
namespace SimplexDensity

def scaleWindow (R : ℕ) : Finset ℤ :=
  Finset.Ico ((R : ℤ) ^ 2) (2 * (R : ℤ) ^ 2)

@[simp] theorem card_scaleWindow (R : ℕ) : (scaleWindow R).card = R ^ 2 := by
  simp only [scaleWindow, Int.card_Ico]
  rw [show 2 * (R : ℤ) ^ 2 - (R : ℤ) ^ 2 = (R : ℤ) ^ 2 by ring]
  rw [← Nat.cast_pow, Int.toNat_natCast]

theorem scaleWindow_pos {R : ℕ} (hR : 0 < R) {n : ℤ}
    (hn : n ∈ scaleWindow R) : 0 < n := by
  have h := (Finset.mem_Ico.mp hn).1
  have hRi : (0 : ℤ) < R := by exact_mod_cast hR
  nlinarith

def scaleWeight (R : ℕ) (n : ℤ) : ℝ :=
  if n ∈ scaleWindow R then 1 / (R : ℝ) ^ 2 else 0

theorem scaleWeight_nonneg (R : ℕ) (n : ℤ) : 0 ≤ scaleWeight R n := by
  unfold scaleWeight
  split_ifs <;> positivity

theorem sum_scaleWeight {R : ℕ} (hR : 0 < R) :
    ∑ n ∈ scaleWindow R, scaleWeight R n = 1 := by
  have hRn : (R : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hR
  simp [scaleWeight, hRn]

def shapeSolutions {K d : ℕ} (v : Configuration K d)
    (A : Finset (Point d)) (n : ℤ) : Finset (Configuration K d) := by
  classical
  exact (Fintype.piFinset fun _ => A).filter fun z => IntegerShape v z n

@[simp] theorem mem_shapeSolutions {K d : ℕ} {v z : Configuration K d}
    {A : Finset (Point d)} {n : ℤ} :
    z ∈ shapeSolutions v A n ↔ (∀ i, z i ∈ A) ∧ IntegerShape v z n := by
  classical
  simp [shapeSolutions, Fintype.mem_piFinset]

theorem shapeSolutions_eq_empty {K d : ℕ} {v : Configuration K d}
    {A : Finset (Point d)} (hA : AvoidsSimilarCopies v A) {n : ℤ} (hn : 0 < n) :
    shapeSolutions v A n = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hzA, hs⟩ := mem_shapeSolutions.mp hz
  exact avoids_integerShape hA hzA hn hs

def configurationCount {K d : ℕ} (v : Configuration K d)
    (R : ℕ) (A : Finset (Point d)) : ℝ :=
  ∑ n ∈ scaleWindow R, scaleWeight R n * (shapeSolutions v A n).card

theorem configurationCount_nonneg {K d : ℕ} (v : Configuration K d)
    (R : ℕ) (A : Finset (Point d)) : 0 ≤ configurationCount v R A := by
  apply Finset.sum_nonneg
  intro n _
  exact mul_nonneg (scaleWeight_nonneg R n) (Nat.cast_nonneg _)

theorem configurationCount_eq_zero {K d : ℕ} {v : Configuration K d}
    {R : ℕ} {A : Finset (Point d)} (hR : 0 < R) (hA : AvoidsSimilarCopies v A) :
    configurationCount v R A = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  rw [shapeSolutions_eq_empty hA (scaleWindow_pos hR hn)]
  simp

/-- The weighted simplex form on a fixed finite ambient support. -/
def countingForm {K d : ℕ} (v : Configuration K d) (R : ℕ)
    (Ω : Finset (Point d)) (F : Fin K → Point d → ℝ) : ℝ := by
  classical
  exact ∑ n ∈ scaleWindow R, scaleWeight R n *
    ∑ z ∈ shapeSolutions v Ω n, ∏ i, F i (z i)

def setIndicator {d : ℕ} (A : Finset (Point d)) (x : Point d) : ℝ :=
  if x ∈ A then 1 else 0

/-- The form on constant-one inputs is the unweighted ambient count. -/
theorem countingForm_one {K d : ℕ} (v : Configuration K d)
    (R : ℕ) (Ω : Finset (Point d)) :
    countingForm v R Ω (fun _ _ => 1) = configurationCount v R Ω := by
  classical
  simp [countingForm, configurationCount]

/-- A configuration-free indicator gives zero in the full weighted form. -/
theorem countingForm_indicator_eq_zero {K d : ℕ} {v : Configuration K d}
    {R : ℕ} {A : Finset (Point d)} (hR : 0 < R) (hA : AvoidsSimilarCopies v A)
    (Ω : Finset (Point d)) :
    countingForm v R Ω (fun _ => setIndicator A) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro n hn
  have hinner : (∑ z ∈ shapeSolutions v Ω n, ∏ i, setIndicator A (z i)) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have hs := (mem_shapeSolutions.mp hz).2
    have hnot : ¬ ∀ i, z i ∈ A := by
      intro hza
      exact avoids_integerShape hA hza (scaleWindow_pos hR hn) hs
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [setIndicator, hi]
  rw [hinner, mul_zero]

end SimplexDensity
