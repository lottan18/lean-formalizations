import LottTheorems.Simplex.MajorMoment
import LottTheorems.Simplex.ScaleSide
import LottTheorems.Simplex.ScaleMajorSum

/-! The uniform small-box and lower cutoff conditions at R=floor(N/B). -/
namespace LottTheorems.Simplex
open MeasureTheory Finset Filter Real Topology
noncomputable section
variable {K B N d : ℕ}

def majorRadius (B N : ℕ) (κ : ℝ) (n : ℕ) :=
  rationalRadius (n+1) ((N:ℝ)^κ) (↑(N/B : ℕ) : ℝ)

def majorDenominators (N : ℕ) (κ : ℝ) := range ⌊(N:ℝ)^κ⌋₊

def MajorScale (K B N : ℕ) (κ c : ℝ) : Prop :=
  0 < N ∧ ∀ n ∈ majorDenominators N κ,
    let r := majorRadius B N κ n
    0 ≤ r ∧ r ≤ 1/(8*((2*N:ℕ):ℝ)) ∧ r < 1/2 ∧
    ∀ θ : SimplexEdge K → ℝ, θ ∈ angleBox r →
      2 ≤ c*N/(majorParameter N n θ)^(K.choose 2+3)

theorem major_radius_aux {R Q X C q : ℝ} (hR : 0 < R) (hQ : 0 < Q) (hX : 0 < X)
    (hC : 0 < C) (hscale : X^2 ≤ C*R^2) (hsmall : 16*C*Q ≤ X) (hq : 1 ≤ q) :
    Q/(q*R^2) ≤ 1/(8*(2*X)) := by
  have h1 := mul_le_mul_of_nonneg_right hsmall hX.le
  have h2 : C*(Q*(8*(2*X))) ≤ C*R^2 := by nlinarith
  have h3 := le_of_mul_le_mul_left h2 hC
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact h3.trans (le_mul_of_one_le_left (sq_nonneg _) hq)

theorem eventually_major_scale (K : ℕ) (hB : 1 < B) {κ c : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1) (hκL : κ*((K.choose 2+3:ℕ):ℝ) < 1) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, MajorScale K B N κ c := by
  let C := (2*(B:ℝ))^2
  have hb : 0 < B := by omega
  have hb' : 0 < (B:ℝ) := by positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hκ1)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [minor_scale_range hB hκ hκ1, eventually_gt_atTop 0,
    hpow.eventually (eventually_ge_atTop (16*C)),
    eventually_gridSide_large (K.choose 2) hc (show 0 < 1+C by positivity) hκL] with N hr hn hlim hgrid
  let Q := (N:ℝ)^κ
  let R : ℝ := ↑(N/B : ℕ)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hR : 2 ≤ R := hr.1.trans hr.2
  have hR' : 0 < R := by linarith
  have hN : 0 < (N:ℝ) := by positivity
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hscale : (N:ℝ)^2 ≤ C*R^2 := by
    have hdiv : (N:ℝ) < (B:ℝ)*R+B := by
      have h₃ := Nat.mod_add_div N B
      have h₄ := Nat.mod_lt N hb
      dsimp [R]
      exact_mod_cast (show N < B*(N/B)+B by omega)
    dsimp [C]
    rw [← mul_pow]
    exact pow_le_pow_left₀ hN.le (by nlinarith) _
  have hsmall : 16*C*Q ≤ (N:ℝ) := by
    change 16*C ≤ (N:ℝ)^(1-κ) at hlim
    refine (mul_le_mul_of_nonneg_right hlim hQ.le).trans_eq ?_
    dsimp [Q]
    rw [← Real.rpow_add hN,sub_add_cancel,Real.rpow_one]
  refine ⟨hn,fun n hmem => ?_⟩
  let q := ((n+1:ℕ):ℝ)
  have hq1 : 1 ≤ q := by dsimp [q]; push_cast; simp
  have hq : 0 < q := by linarith
  have hqQ : q ≤ Q := (Nat.cast_le.mpr (show n+1 ≤ ⌊Q⌋₊ from mem_range.mp hmem)).trans
    (Nat.floor_le hQ.le)
  have hbox : majorRadius B N κ n ≤ 1/(8*((2*N:ℕ):ℝ)) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact major_radius_aux hR' hQ hN hC hscale hsmall hq1
  have hnn : 0 ≤ majorRadius B N κ n := div_nonneg hQ.le (mul_nonneg hq.le (sq_nonneg R))
  refine ⟨hnn,hbox,hbox.trans_lt ?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  intro θ hθ
  have h := major_parameter_le hq hqQ hR' (norm_nonneg θ) (angleBox_norm hnn hθ) hscale
  rw [show majorParameter N n θ = q*(1+(N:ℝ)^2*‖θ‖) by simp [majorParameter,q]]
  exact hgrid _ (hq.trans_le h.1) h.2

end
end LottTheorems.Simplex
