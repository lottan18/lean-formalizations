import GroupIntersective.SparseWindow
/-! Uniformity in the auxiliary modulus, the level and the residue.
These inequalities check the size hypotheses of Theorem A and the
length and modulus constraints on the output of either alternative. -/
noncomputable section
open Real Finset Polynomial
namespace GroupIntersective.Sparse.Window

variable {ε C α X : ℝ} {k t R j : ℕ} (w : Window k ε C α X)
include w

theorem hX : 0 < X := by linarith [w.hx]
theorem hL0 : 0 < loss α := by linarith [w.hL]
theorem hB1 : 1 ≤ (loss α)^(1+ε) := by linarith [w.hB,w.hL]
theorem hB0 : 0 < (loss α)^(1+ε) := by linarith [w.hB1]

theorem modulus_small (hR : 0 < R) (hr : log R ≤ 11*(loss α)^(1+ε)) :
    (R:ℝ) ≤ X := (log_le_log_iff (by positivity) w.hX).mp
  (by linarith [w.spare,w.hB0])

theorem first_bound (ht : 0 < t) (ht' : (t:ℝ) ≤ arcCount (ε/6) C α) :
    log (firstModulus t ((loss α)^(1+ε))) ≤ 5*(loss α)^(1+ε) :=
  first_cost ht ht' w.hB0.le (w.log_arc.trans w.hB)

theorem slice_log (hR : 0 < R) (hr : log R ≤ 5*(loss α)^(1+ε)) (b : ZMod R) :
    1 ≤ (length X b:ℝ) ∧ 500*(loss α)^(1+ε)*loss α ≤ log (length X b) := by
  let : NeZero R := ⟨hR.ne'⟩
  let n := (length X b:ℝ)
  let Y := 500*(loss α)^(1+ε)*loss α
  have hY : 0 ≤ Y := by unfold Y; have := w.hL0; positivity
  have hs : 2*exp Y ≤ X / R := by
    rw [le_div_iff₀ (by positivity : 0 < (R:ℝ))]
    apply (log_le_log_iff (by positivity) w.hX).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num)
      (by positivity),log_exp]
    unfold Y
    linarith [w.ample,w.spare,w.hB1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he : 1 ≤ exp Y := one_le_exp hY
  have hl : X/R - 1 ≤ n := by
    unfold n length
    linarith [(abs_le.mp (slice_length b w.hX.le)).1]
  have hn : exp Y ≤ n := by linarith
  exact ⟨he.trans hn,(le_log_iff_exp_le ((exp_pos _).trans_le hn)).mpr hn⟩

theorem level_size (hR : 0 < R) (hr : log R ≤ 5*(loss α)^(1+ε)) (b : ZMod R) :
    let n : ℝ := length X b
    1 ≤ n ∧ 2*n^(-(1:ℝ)/2) < α ∧
      (arcCount (ε/6) C α)^2 ≤ n^(1/(32 * loss α)) := by
  intro n
  obtain ⟨hn,hln⟩ := w.slice_log hR hr b
  have hn0 : 0 < n := by change 1 ≤ n at hn; linarith
  change 500*(loss α)^(1+ε)*loss α ≤ log n at hln
  have hL := w.hL0
  refine ⟨hn,?_,?_⟩
  · apply (log_lt_log_iff (by positivity) w.ha).mp
    rw [log_mul (by norm_num) (by positivity),log_rpow hn0]
    have heq : loss α = -log α := by rw [loss,one_div,log_inv]
    linarith [w.hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      mul_le_mul_of_nonneg_right w.hB1 hL.le]
  · have hd := w.arc_pos
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_rpow hn0,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    norm_num
    linarith [mul_le_mul_of_nonneg_right w.hB hL.le,
      mul_le_mul_of_nonneg_right w.log_arc hL.le,mul_pos w.hB0 hL]

theorem selected_bound (ht : 0 < t) (ht' : (t:ℝ) ≤ arcCount (ε/6) C α)
    {S : Finset ℕ} (hS : S ⊆ family (arcCount (ε/6) C α) ((loss α)^(1+ε)) t)
    (hj : 1 ≤ S.card) :
    log (↑(firstModulus t ((loss α)^(1+ε)) * modulus S):ℝ) ≤
      11*(loss α)^(1+ε)*S.card := by
  have hpos := first_pos ht.ne' ((loss α)^(1+ε))
  have hpos' := family_modulus_pos hS
  have hbound : ∑ p ∈ S, log p ≤ (S.card:ℝ)*(2*(loss α)^(1+ε)) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp0,hp'⟩ := family_size (hS hp)
    apply (log_le_log (by positivity) hp').trans
    rw [log_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (w.log_arc.trans w.hB) (by norm_num)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),modulus,Nat.cast_prod,
    log_prod (fun p hp => by exact_mod_cast (family_size (hS hp)).1.ne')]
  have hj' : (1:ℝ) ≤ S.card := by exact_mod_cast hj
  linarith [w.first_bound ht ht',mul_le_mul_of_nonneg_left hj' w.hB0.le,w.hB0]

omit w in
theorem scaled_cost {h : ℤ[X]} (hi : IsIntersective h)
    (w' : Window h.natDegree ε C α X) (hR : 0 < R)
    (hr : log R ≤ 11*(loss α)^(1+ε)*j) (hj : 1 ≤ j) :
    log (2*(scale hi R:ℝ)) ≤ (11*(h.natDegree:ℝ)+1)*(loss α)^(1+ε)*j := by
  have hp := scale_pos hi R
  have hlog := log_le_log (by exact_mod_cast hp : 0 < (scale hi R:ℝ))
    (show (scale hi R:ℝ) ≤ (R:ℝ)^h.natDegree by exact_mod_cast scale_upper hi hR)
  rw [log_pow] at hlog
  rw [log_mul (by norm_num) (by positivity)]
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) h.natDegree),
    one_le_mul_of_one_le_of_one_le w'.hB1 hj',
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end GroupIntersective.Sparse.Window
