import GroupIntersective.SparseHigh

/-! End of §12, including the scale of Q=t∏p² in (12.10) and the
conversion of the gain of Lemma 5.4 to conclusion (2), j=1. -/
noncomputable section
open Real Finset Polynomial Filter
namespace GroupIntersective.Sparse

variable {ε C X D δ ξ b η c : ℝ} {k t Q : ℕ} {h : ℤ[X]} {hi : IsIntersective h}
  {A : Finset ℤ} {α : ℝ}

theorem shift_bound (w : Window k ε C α X) (hξ : |ξ| ≤ arcRadius C α X) :
    log (max 1 (|ξ| * X)) ≤ 3*(loss α)^(1+ε) := by
  have hh : |ξ| * X ≤ C*(loss α)^2 := (le_div_iff₀ w.hX).mp hξ
  have hpos := w.hL0
  have hc : 0 < C := by linarith [w.hC]
  have hm : max 1 (|ξ| * X) ≤ C*(loss α)^2 :=
    max_le (one_le_mul_of_one_le_of_one_le w.hC (one_le_pow₀ w.hL)) hh
  apply (log_le_log (by positivity) hm).trans
  rw [log_mul hc.ne' (by positivity),log_pow,Nat.cast_ofNat]
  linarith [log_le_sub_one_of_pos hpos,w.hC',w.hB,w.hL]

theorem first_conditions (w : Window k ε C α X) (hξ : |ξ| ≤ arcRadius C α X)
    (hη : 0 < η) (hη' : -log η ≤ loss α) (ht : 0 < t)
    (ht' : (t:ℝ) ≤ arcCount (ε/6) C α) :
    let R := firstModulus t ((loss α)^(1+ε))
    |ξ| ≤ 1/(2*(R:ℝ)) ∧ (R:ℝ)^3 ≤ η*X^2 ∧ 3*(R:ℝ) ≤ X := by
  intro R
  have hr : log R ≤ 5*(loss α)^(1+ε) := w.first_bound ht ht'
  have hr' : 0 < R := first_pos ht.ne' _
  have hx := w.hX
  have hl := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (by positivity),← mul_le_mul_iff_left₀ hx,one_mul]
    calc
      _ ≤ max 1 (|ξ| *X) * (2*(R:ℝ)) := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ X := by
        apply (log_le_log_iff (by positivity) hx).mp
        rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
        linarith [shift_bound w hξ,w.hB1,w.spare]
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,log_mul hη.ne' (by positivity),log_pow]
    norm_num
    linarith [w.hB,w.spare,w.hB1]
  · apply (log_le_log_iff (by positivity) hx).mp
    rw [log_mul (by norm_num) (by positivity)]
    linarith [w.spare,w.hB1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

theorem low_cost (hi : IsIntersective h) (w : Window h.natDegree ε C α X)
    (hξ : |ξ| ≤ arcRadius C α X) (hc : 0 < c) (hη : 0 < η)
    (hD : 11*(h.natDegree:ℝ)+4+|log (c*η)| ≤ D)
    (hp : 0 < Q) (hq : log Q ≤ 5*(loss α)^(1+ε)) :
    X * exp (-D * (loss α)^(1+ε)) ≤
      c * η * X / ((scale hi Q:ℝ) * max 1 (|ξ| * X)) := by
  have hx := w.hX
  have hs := scale_pos hi Q
  have ht := Window.scaled_cost hi w hp (j:=1) (by
    rw [Nat.cast_one,mul_one]; linarith [w.hB0]) le_rfl
  rw [Nat.cast_one,mul_one,log_mul (by norm_num) (by positivity)] at ht
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hx.ne' (exp_pos _).ne',log_exp,log_div (by positivity) (by positivity),
    log_mul (by positivity) hx.ne',log_mul (by positivity : (scale hi Q:ℝ) ≠ 0)
      (by positivity)]
  linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2),shift_bound w hξ,
    neg_le_abs (log (c*η)),le_mul_of_one_le_right (abs_nonneg (log (c*η))) w.hB1,
    mul_le_mul_of_nonneg_right hD w.hB0.le]

theorem sparse_fourier (hi : IsIntersective h)
    (he : 0 < ε) (he' : ε < 6) : SparseFourier hi ε := by
  intro C b hC hb
  obtain ⟨η,c,hη,hη',hc,hlow⟩ := low_progression hi he he' hb
  let D := max (2+|log b|) (11*(h.natDegree:ℝ)+4+|log (c*η)|)
  let δ := min b (η/20)
  have hD : 11*(h.natDegree:ℝ)+1 ≤ D := by
    apply le_trans _ (le_max_right _ _)
    linarith [abs_nonneg (log (c*η))]
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := (min_le_right _ _).trans (by linarith)
  obtain ⟨a,ha,ha',hw⟩ := eventually_window h.natDegree he he' hC _
    ((high_mass he he' hb).and (eventually_ge_atTop (-log η)))
  refine ⟨a,D,δ,ha,ha',le_max_left _ _,hδ,min_le_left _ _,?_⟩
  filter_upwards [hw] with X hwindow
  intro ℓ A _ _ hA _ hgo hu hf
  obtain ⟨w,hm,hηL⟩ := hwindow _ hgo hu
  obtain ⟨ξ,hξ,hfreq⟩ := hf
  by_contra hno
  have hh := hm h hi C X D δ ξ A rfl w hA hD hδ hδ' hno
  obtain ⟨t,ht,hle,x,n,hn,hP,hsize,hgain⟩ := hlow _ _ _ _ _ w.hx hA w.ha
    hfreq hh (fun _ ht ht' => first_conditions w hξ hη hηL ht ht')
  apply hno
  let Q := firstModulus t ((loss (density A X))^(1+ε))
  have hQ : 0 < Q := first_pos ht.ne' _
  refine ⟨Q,n,x,hQ,hn,hP,1,le_rfl,?_,?_,?_⟩
  · rw [Nat.cast_one]; linarith [w.hL]
  · rw [Nat.cast_one,mul_one]
    exact (low_cost hi w hξ hc hη (le_max_right _ _) hQ (w.first_bound ht hle)).trans hsize
  · rw [pow_one,mul_comm]
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl (min_le_right _ _)) w.ha.le).trans hgain

end GroupIntersective.Sparse
