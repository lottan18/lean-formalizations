import OddPowers.Fourier

/-! # The weights (1.2)–(1.3) and absolute convergence in (1.5) -/
noncomputable section
open Real Finset
namespace OddPowers
variable {N k s n : ℕ}

def Represents (k s n : ℕ) := ∃ a : Fin s → ℕ, (∀ j, 0 < a j) ∧ (∑ j, a j^k) = n

def solutions (k s n : ℕ) :=
  (Fintype.piFinset (fun _ : Fin s => Icc 1 n)).filter (fun a => (∑ j, a j^k) = n)

theorem mem_solutions (hk : 0 < k) {a : Fin s → ℕ} :
    a ∈ solutions k s n ↔ (∀ j, 0 < a j) ∧ (∑ j, a j^k) = n := by
  rw [solutions,mem_filter,Fintype.mem_piFinset]
  refine ⟨fun h => ⟨fun i => (mem_Icc.mp (h.1 i)).1,h.2⟩,fun h => ⟨fun i => ?_,h.2⟩⟩
  exact mem_Icc.mpr ⟨h.1 i,(Nat.le_self_pow hk.ne' _).trans
    ((single_le_sum (f:=fun j => a j^k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq h.2)⟩

def count (k n : ℕ) (c : Fin s → ℕ) : ℝ :=
  ∑ a ∈ solutions k s n, ∏ j, (a j:ℝ)^(c j)

def mu (k N : ℕ) (c : Fin s → ℕ) (n : ℕ) : ℝ :=
  count k n c * exp (-(n:ℝ)/N)

def transform (w : ℕ → ℝ) (α : ℝ) := ∑' n : ℕ, 2 * w n * wave n α

def Supported (k s : ℕ) (w : ℕ → ℝ) : Prop := ∀ n, w n ≠ 0 → Represents k s n

theorem count_support (hk : 0 < k) (c : Fin s → ℕ) (hn : count k n c ≠ 0) :
    Represents k s n := by
  obtain ⟨a,ha,_⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact ⟨a,(mem_solutions hk).mp ha⟩

theorem mu_support (hk : 0 < k) (c : Fin s → ℕ) (N : ℕ) :
    Supported k s (mu k N c) := by
  intro n hn
  exact count_support hk c (left_ne_zero_of_mul hn)

theorem count_bound (k n : ℕ) (c : Fin s → ℕ) :
    |count k n c| ≤ (n:ℝ)^(s+∑ j, c j) := by
  have he : (solutions k s n).card ≤ n^s := by
    unfold solutions
    refine (card_filter_le _ _).trans_eq ?_
    rw [Fintype.card_piFinset_const,Nat.card_Icc,Nat.add_sub_cancel]
  have hb (a) (ha : a ∈ solutions k s n) : |∏ j, (a j:ℝ)^(c j)| ≤ (n:ℝ)^(∑ j, c j) := by
    rw [abs_of_nonneg (by positivity),← prod_pow_eq_pow_sum]
    exact prod_le_prod (by intros; positivity) fun i _ =>
      pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr
        (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp ha).1 i)).2) _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const,nsmul_eq_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity)

theorem mu_summable (k : ℕ) (hN : 0 < N) (c : Fin s → ℕ) : Summable (mu k N c) := by
  apply Summable.of_norm_bounded
    (summable_pow_mul_exp_neg_nat_mul (s+∑ j, c j) (by positivity : 0 < (N:ℝ)⁻¹))
  intro n
  rw [mu,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),
    show -(n:ℝ)/N = -(N:ℝ)⁻¹*n by ring]
  exact mul_le_mul_of_nonneg_right (count_bound k n c) (exp_pos _).le

theorem transform_bound (w : ℕ → ℝ) (n : ℕ) (α : ℝ) :
    ‖2*w n*wave n α‖ ≤ 2*|w n| := by
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

theorem transform_cont {w : ℕ → ℝ} (hw : Summable w) : Continuous (transform w) :=
  continuous_tsum (fun _ => by fun_prop) (hw.abs.mul_left 2) (transform_bound w)

end OddPowers
