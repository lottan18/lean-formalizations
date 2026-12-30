import Progressions.Divisor
import Progressions.RepairedInput
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification Real Filter
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Divisor
variable {d N W : ℕ} {K u : ℝ} {χ : ℝ → ℝ}

theorem crude (hχ : ∀ t, |χ t| ≤ K) (hw : 0 < W) (hN : 1 < N)
    (hu : 0 < u) (hu' : u ≤ 1) (n : ℕ) :
    localWeight χ W ((N:ℝ)^u) n ≤ (log N * K^2) * τ n ^ 2 := by
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hr := one_lt_rpow hN' hu
  have hK := (abs_nonneg _).trans (hχ 0)
  have hs : scale W ((N:ℝ)^u) ≤ log N := by
    rw [scale,div_le_iff₀ (by positivity),mul_comm (log _),log_rpow (by positivity)]
    exact mul_le_mul (by exact_mod_cast Nat.totient_le W)
      (mul_le_of_le_one_left (log_pos hN').le hu') (mul_nonneg hu.le (log_pos hN').le)
      (by positivity)
  have hm : |mollified χ ((N:ℝ)^u) n| ≤ τ n * K := by
    unfold mollified
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => K) ?_).trans ?_)
    · intro a _
      rw [abs_mul]
      have hμ : |(ArithmeticFunction.moebius a:ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=a))
      exact (mul_le_mul hμ (hχ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp [τ]
  rw [localWeight,← sq_abs (mollified _ _ _)]
  exact (mul_le_mul hs (pow_le_pow_left₀ (abs_nonneg _) hm 2) (sq_nonneg _) (log_pos hN').le).trans_eq
    (by ring)

theorem divisor_progression [NeZero N] (hw : 0 < W) {D b : ℕ}
    (hD : W*N + b ≤ D) (k : ℕ) (hk : 0 < k) :
    average (fun y : ZMod N => τ (W*y.val+b) ^ k) ≤
      D * (1 + log D)^(2^k) / N := by
  let f (y : ZMod N) := W*y.val + b
  have hi : Function.Injective f := by
    intro x y e
    have he : x.val = y.val := Nat.eq_of_mul_eq_mul_left hw (Nat.add_right_cancel e)
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun z : ℕ => (z : ZMod N)) he
  have hs : univ.image f ⊆ insert 0 (Icc 1 D) := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    have hu : f a ≤ D := le_trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left W (ZMod.val_lt a).le) b) hD
    simp only [mem_insert,mem_Icc]
    omega
  rw [average,ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ∑ x ∈ univ.image f, τ x ^ k := (sum_image hi.injOn).symm
    _ ≤ ∑ x ∈ insert 0 (Icc 1 D), τ x ^ k :=
      sum_le_sum_of_subset_of_nonneg hs (by intros;unfold τ;positivity)
    _ = ∑ x ∈ Icc 1 D, τ x ^ k := by
      rw [sum_insert (by simp)]
      simp [τ,zero_pow hk.ne']
    _ ≤ _ := moments _ _

theorem coordinate [NeZero N] (i : Fin d) (f : ZMod N → ℝ) :
    average (fun x : Box d N => f (x i)) = average f := by
  let F := fun a (x : Box d N) => f (a+x i)
  have ha (a) : average (F a) = average (fun x : Box d N => f (x i)) :=
    average_add_left (fun _ => a : Box d N) (fun t => f (t i))
  have hx (x : Box d N) : average (fun a => F a x) = average f :=
    average_equiv (Equiv.addRight (x i)) f
  simpa only [ha,hx,average_const] using average_comm F

theorem local_moment [NeZero N] (hw : 0 < W) (hN : 1 < N)
    (hu : 0 < u) (hu' : u ≤ 1) (hχ : ∀ t, |χ t| ≤ K)
    {D b : ℕ} (hD : W*N + b ≤ D) (k : ℕ) (hk : 0 < k) :
    average (fun y : ZMod N => localWeight χ W ((N:ℝ)^u) (W*y.val+b) ^ k) ≤
      (log N * K^2)^k * (D * (1 + log D)^(2^(2*k)) / N) := by
  have hl := log_pos (by exact_mod_cast hN : (1:ℝ) < N)
  apply le_trans _ (mul_le_mul_of_nonneg_left (divisor_progression hw hD _ (by positivity))
    (by positivity))
  rw [← average_const_mul]
  apply average_mono
  intro y
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (local_nonneg _ hw
    (one_lt_rpow (by exact_mod_cast hN : (1:ℝ) < N) hu) _) (crude hχ hw hN hu hu' _) k

end Progressions.Divisor
