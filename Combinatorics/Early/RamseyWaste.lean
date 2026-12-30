import Early.RamseyAccumulation

/-! Theorem 3.7. For k = t+4 the initial accumulation is the
geometric sum in Definition accumulation. The second term is indexed
by n = r−j so that its index set is empty when r = 2. -/

noncomputable section
open Finset
namespace Early.Ramsey
variable {r t : ℕ} {F : State r → ℝ} {g : ℕ → ℝ}

def accumulation (r t : ℕ) :=
  ((r:ℝ)-2)*fact r*((partialE r-1)*(∑ i ∈ range (t+1), fact r ^ i) - fact r ^ t)

lemma accumulation_step (r t : ℕ) :
    accumulation r (t+1) = layerBound r r (accumulation r t) := by
  unfold accumulation layerBound
  rw [sum_range_succ']
  simp only [pow_succ,← sum_mul]
  ring

lemma accumulation_lower (h : Descends F g) (hr : 2 ≤ r) (t : ℕ) :
    accumulation r t ≤ remainder F g (diag r (t+2)) := by
  induction t with
  | zero =>
    have hl : -((r:ℝ)-2) ≤ remainder F g (diag r 1) := by
      have he : (2:ℝ) ≤ r := by exact_mod_cast hr
      exact le_trans (by linarith) (h.remainder_nonneg _)
    have he : accumulation r 0 = layerBound r r (-((r:ℝ)-2)) := by
      simp [accumulation,layerBound]
      ring
    rw [he]
    exact layer_diagonal h hr le_rfl hl (fun _ => rfl)
  | succ n ih =>
    rw [accumulation_step]
    exact layer_diagonal h hr (by omega) ih (by omega)

lemma fact_gt_one (hr : 2 ≤ r) : 1 < fact r := by
  have h := Nat.self_le_factorial r
  unfold fact
  exact_mod_cast (show 1 < r.factorial by omega)

lemma accumulation_eq (hr : 2 ≤ r) (t : ℕ) :
    accumulation r t = ((r:ℝ)-2)*fact r*
      ((partialE r-1)*((fact r^(t+1)-1)/(fact r-1)) - fact r^t) := by
  rw [accumulation,← geom_sum_eq (fact_gt_one hr).ne']

lemma waste_formula (h : Descends F g) (hr : 2 ≤ r) (t : ℕ) :
    accumulation r t + (∑ n ∈ Icc 3 r, multiplicity r (t+2) n * prize g n) ≤
      F (diag r (t+2)) := by
  have hu := accumulation_lower h hr t
  rw [remainder,totalReward_diag (by omega)] at hu
  exact le_sub_iff_add_le.mp hu

theorem theorem_3_7 (hr : 2 ≤ r) (t : ℕ) :
    ((r:ℝ)-2)*fact r*((partialE r-1)*((fact r^(t+1)-1)/(fact r-1)) - fact r^t) +
      (∑ n ∈ Icc 3 r, multiplicity r (t+2) n * prize triWaste n) ≤
        waste (diag r (t+2)) := by
  rw [← accumulation_eq hr]
  exact waste_formula waste_descends hr t

end Early.Ramsey
