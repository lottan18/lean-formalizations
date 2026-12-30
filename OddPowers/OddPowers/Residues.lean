import OddPowers.Tail
import PaperLib.NumberTheory.Analytic.WeylSum.Differencing

/-! The complete rational factor of the main term and the error from
partial periods, by summation by parts in the residue variable. -/
noncomputable section
open Finset CircleMethod
namespace OddPowers

variable {k M q L : ℕ} {a : ℤ} {z : ℂ} {B : ℝ}

def term (k : ℕ) (α : ℝ) (n : ℕ) := stdExp (α * (n:ℝ)^k)

def weighted (k M : ℕ) (ρ α : ℝ) :=
  ∑ i ∈ range M, term k α (i+1) * (Real.exp (-ρ * ((i:ℝ)+1)^k):ℂ)

def parameter (ρ β : ℝ) : ℂ := (ρ:ℂ) - 2 * Real.pi * Complex.I * β

@[simp] lemma parameter_re (ρ β : ℝ) : (parameter ρ β).re = ρ := by
  simp [parameter]

lemma term_factor (k : ℕ) (ρ α β : ℝ) (n : ℕ) :
    term k α n * (Real.exp (-ρ*(n:ℝ)^k):ℂ) =
      term k β n * kernel k (parameter ρ (α-β)) n := by
  simp only [term,kernel,stdExp,parameter,Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma term_rat (k : ℕ) (a : ℤ) (q : ℕ) [NeZero q] (n : ℕ) :
    term k (a/q) n = ZMod.stdAddChar ((a:ZMod q)*(n:ZMod q)^k) := by
  have h := stdExp_div_eq_stdAddChar (q:=q) (a*(n:ℤ)^k)
  push_cast at h
  rw [term,div_mul_eq_mul_div,h]

lemma term_periodic [NeZero q] (k : ℕ) (a : ℤ) (j n : ℕ) :
    term k (a/q) (q*j+n) = term k (a/q) n := by
  simp only [term_rat,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]

lemma term_complete [NeZero q] (k : ℕ) (a : ℤ) :
    partialSum (term k (a/q)) q = complete k q a := by
  unfold partialSum complete
  refine sum_bij (fun n _ => (n:ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro i hi j hj he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hi),
      ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val he
  · exact fun b _ => ⟨b.val,mem_range.mpr b.val_lt,b.natCast_zmod_val⟩
  exact fun i _ => term_rat k a q i

lemma split_sum [NeZero q] (k L : ℕ) (a : ℤ) (z : ℂ) :
    ∑ i ∈ range (q*L), term k (a/q) i * kernel k z i =
      ∑ r ∈ range q, term k (a/q) r * track k z q L r := by
  induction L with
  | zero => simp [track]
  | succ n ih =>
    have he (r : ℕ) : track k z q (n+1) r =
        track k z q n r + kernel k z ((q:ℝ)*n+r) := sum_range_succ _ n
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [he,mul_add,term_periodic,Nat.cast_add,Nat.cast_mul]
    rw [sum_add_distrib]

lemma sum_periods [NeZero q] (hk : 0 < k) (hz : 0 < z.re)
    (hM : 1 ≤ M) (hT : (M:ℝ) ≤ (q:ℝ)*L) (ht : Tail k M z.re)
    (h : ‖z‖ * step k q (q*L+q) ≤ 1/8)
    (hB : ∀ n ≤ q, ‖partialSum (term k (a/q)) n‖ ≤ B) :
    ‖∑ i ∈ range (q*L), term k (a/q) i * kernel k z i -
      complete k q a / q * model k z‖ ≤ 21 * B := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (NeZero.pos q)
  have hB0 := (norm_nonneg _).trans (hB q le_rfl)
  let g (r : ℕ) := track k z q L r
  have hd : ∑ i ∈ range q, ‖g i - g (i+1)‖ ≤ 10 := by
    have hi (i : ℕ) (h : i ≤ q) : (i:ℝ) ∈ Set.Icc (0:ℝ) q :=
      ⟨by positivity,by exact_mod_cast h⟩
    have hu (i : ℕ) (hi' : i ∈ range q) : ‖g i - g (i+1)‖ ≤ 10/q := by
      have he := track_diff hz hq h (hi (i+1) (mem_range.mp hi')) (hi i (mem_range.mp hi').le)
      simpa only [g,Nat.cast_succ,sub_add_cancel_left,sub_add_eq_sub_sub,sub_self,zero_sub,
        abs_neg,abs_one,mul_one] using he
    apply (sum_le_sum hu).trans
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hq.ne']
  rw [split_sum,← term_complete]
  change ‖(∑ i ∈ range q, term k (a/q) i * g i) - _‖ ≤ _
  rw [abel,div_mul_eq_mul_div,mul_div_assoc]
  have hm : ‖g q - model k z / (q:ℂ)‖ ≤ 11 :=
    track_mean hk hz (by exact_mod_cast (NeZero.pos q)) hM hT ht h
  rw [add_sub_right_comm,← mul_sub]
  apply (norm_add_le _ _).trans
  have hr : ‖∑ i ∈ range q, partialSum (term k (a/q)) (i+1) * (g i-g (i+1))‖ ≤ B*10 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hd hB0)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB (i+1) (mem_range.mp hi)) (norm_nonneg _)
  rw [norm_mul]
  exact (add_le_add (mul_le_mul (hB q le_rfl) hm (norm_nonneg _) hB0) hr).trans (by linarith)

end OddPowers
