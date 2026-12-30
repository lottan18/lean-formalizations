import GroupIntersective.BumpAverage

/-! Uniform convergence of the translated cutoff averages.
Every displacement after index k has absolute value at most radius k. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped ContDiff Topology
namespace GroupIntersective.Cutoff

def tent (x : ℝ) := max 0 (min 1 (8 * (7/16 - |x-1/2|)))

theorem tent_lip (x y : ℝ) : |tent x - tent y| ≤ 8 * |x-y| := by
  have h := abs_le.mp (abs_abs_sub_abs_le_abs_sub (x-1/2) (y-1/2))
  rw [sub_sub_sub_cancel_right] at h
  unfold tent
  have hp := abs_nonneg (x-y)
  simp only [max_def,min_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

def stage (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => tent
  | m+1 => avg (width k) (stage (k+1) m)
termination_by m => m

theorem stage_cont (k m : ℕ) : Continuous (stage k m) := by
  induction m generalizing k with
  | zero => rw [stage]; unfold tent; fun_prop
  | succ m ih => rw [stage]; exact avg_cont (ih _) _

theorem stage_range (k m : ℕ) (x : ℝ) : stage k m x ∈ Icc (0:ℝ) 1 := by
  induction m generalizing k x with
  | zero => rw [stage]; exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  | succ m ih =>
    rw [stage]
    exact avg_mem (width_pos _) (stage_cont _ _) (fun t _ => ih _ _)

theorem stage_zero (k m : ℕ) {x : ℝ} (hx : 7/16 + radius k ≤ |x-1/2|) :
    stage k m x = 0 := by
  induction m generalizing k x with
  | zero =>
    rw [stage,tent,max_eq_left]
    exact min_le_of_right_le (by linarith [radius_pos k])
  | succ m ih =>
    rw [stage]
    rw [← mem_singleton_iff,← Icc_self]
    apply avg_mem (width_pos k) (stage_cont _ _)
    intro t ht
    have he : 7/16 + radius (k+1) ≤ |x+t-1/2| := by
      have ha := abs_sub (x+t-1/2) t
      rw [show x+t-1/2-t = x-1/2 by ring] at ha
      have hb : |t| ≤ radius k - radius (k+1) := abs_le.mpr ht
      linarith
    rw [ih _ he]
    exact ⟨le_rfl,le_rfl⟩

theorem stage_error (k m : ℕ) (x : ℝ) :
    |stage k m x - tent x| ≤ 8 * radius k := by
  induction m generalizing k x with
  | zero => rw [stage,sub_self,abs_zero]; exact mul_nonneg (by norm_num) (radius_pos k).le
  | succ m ih =>
    rw [stage]
    have he := avg_bound (width_pos k) (stage_cont (k+1) m)
      (continuous_const (y:=tent x)) (x:=x) (y:=x) (C:=8 * radius k)
    rw [avg_const (width_pos k)] at he
    apply he
    intro t ht
    have h := tent_lip (x+t) x
    rw [add_sub_cancel_left] at h
    have ht' : |t| ≤ radius k - radius (k+1) := abs_le.mpr ht
    exact (abs_sub_le _ (tent (x+t)) _).trans (by linarith [ih (k+1) (x+t)])

theorem stage_cauchy_bound (k n m : ℕ) (h : n ≤ m) (x : ℝ) :
    |stage k m x - stage k n x| ≤ 8 * radius (k+n) := by
  induction n generalizing k m x with
  | zero => rw [stage, Nat.add_zero]; exact stage_error _ _ _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [stage,stage,show k+n.succ = k+1+n by omega]
      exact avg_bound (width_pos k) (stage_cont _ _) (stage_cont _ _)
        fun t _ => ih _ _ (by omega) _

end GroupIntersective.Cutoff
