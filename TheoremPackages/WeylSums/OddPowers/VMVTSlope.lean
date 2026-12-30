import OddPowers.VMVTBase
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
## The iteration in the proof of decoupling

These are the coefficients from (4.5) of Guo, Li, Yung and Zorin-Kranich.
Iterate finitely, beginning at zero for the mixed terms and one for the linear
term. The sum of the interior coefficients increases by (d−1)/d at each step.
-/
noncomputable section
open Finset
namespace OddPowers.VMVT


variable {d n l : ℕ}

def slope (d : ℕ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | n+1, j => if j = 0 then 1 else
      slope d n (d-j) / j + ((d-j : ℕ):ℝ) / ((d-j:ℕ)+1:ℝ) * slope d n (j-1)

@[simp] lemma slope_zero (d n : ℕ) : slope d n 0 = 1 := by cases n <;> simp [slope]

lemma slope_succ (d n : ℕ) (hl : 0 < l) :
    slope d (n+1) l = slope d n (d-l) / l +
      ((d-l : ℕ):ℝ) / ((d-l:ℕ)+1:ℝ) * slope d n (l-1) := by
  rw [slope,if_neg hl.ne']

lemma reflect_sum (d : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Ico 1 d, f (d-j) = ∑ j ∈ Ico 1 d, f j := by
  refine sum_bij' (fun a _ => d-a) (fun a _ => d-a) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_Ico] at *
    omega
  · intro a ha
    simp only [mem_Ico] at *
    omega
  · intro a ha
    exact Nat.sub_sub_self (mem_Ico.mp ha).2.le
  · intro a ha
    exact Nat.sub_sub_self (mem_Ico.mp ha).2.le
  · intros; rfl

lemma slope_sum_step (hd : 2 ≤ d) (n : ℕ) :
    ∑ j ∈ Ico 1 d, slope d (n+1) j = (∑ j ∈ Ico 1 d, slope d n j) +
      ((d:ℝ)-1)/d := by
  let f (j : ℕ) := slope d n j / ((d-j:ℕ):ℝ)
  let g (j : ℕ) := (((d-j:ℕ):ℝ)-1)/((d-j:ℕ):ℝ)*slope d n j
  have eq : ∀ j ∈ Ico 1 d, slope d (n+1) j = f (d-j) + g (j-1) := by
    intro j hj
    obtain ⟨hj,hjd⟩ := mem_Ico.mp hj
    have e : d-(j-1) = d-j+1 := by omega
    rw [slope_succ _ _ hj]
    simp only [f,g,Nat.sub_sub_self hjd.le,e,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have ee : ∀ j ∈ Ico 1 d, slope d n j = f j + g j := by
    intro j hj
    have hx : 0 < d-j := Nat.sub_pos_of_lt (mem_Ico.mp hj).2
    have hx' : ((d-j : ℕ):ℝ) ≠ 0 := by positivity
    unfold f g
    field_simp
    ring
  rw [sum_congr rfl eq,sum_add_distrib,reflect_sum d f,sum_congr rfl ee,sum_add_distrib,
    add_assoc]
  congr 1
  have hg : g (d-1) = 0 := by
    unfold g
    rw [show d-(d-1) = 1 by omega,Nat.cast_one]
    ring
  have hz : g 0 = ((d:ℝ)-1)/d := by simp [g]
  rw [←hz,sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  have ht := sum_range_sub g (d-1)
  rw [sum_sub_distrib,hg] at ht
  simp only [Nat.add_comm 1] at *
  linarith

lemma slope_sum (hd : 2 ≤ d) (n : ℕ) :
    ∑ j ∈ Ico 1 d, slope d n j = n * (((d:ℝ)-1)/d) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact sum_eq_zero fun i hi => by
      have h : i ≠ 0 := by have := (mem_Ico.mp hi).1; omega
      simp [slope,h]
  | succ n ih => rw [slope_sum_step hd,ih,Nat.cast_succ,add_mul,one_mul]

lemma slope_large (hd : 2 ≤ d) (R : ℝ) :
    ∃ n l : ℕ, 1 ≤ l ∧ l < d ∧ R < slope d n l := by
  have hr : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hp : 0 < ((d:ℝ)-1)/d := div_pos (by linarith) (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (((Ico 1 d).card:ℝ)*R / (((d:ℝ)-1)/d))
  rw [div_lt_iff₀ hp,←slope_sum hd] at hn
  by_contra! h
  apply hn.not_ge
  calc
    _ ≤ ∑ _ ∈ Ico 1 d, R :=
      sum_le_sum fun i hi => h n i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
    _ = _ := by simp

end OddPowers.VMVT
end

