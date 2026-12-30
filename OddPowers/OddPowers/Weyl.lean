import OddPowers.Residues

/-! Weyl sums and admissibility.

Throughout we use (2.22). The denominator of the last term in (1.1)
is printed as X^(1/k), whereas (2.22), the proof, and the classical
estimate all have X^k. Only integer cutoffs are needed here.
The classical exponent is supplied by the vendored differencing proof. -/

noncomputable section
open CircleMethod Finset Real
namespace OddPowers

def weylSize (k : ℕ) (σ δ P q : ℝ) :=
  P^(1+δ) * (q⁻¹ + P⁻¹ + q/P^k)^σ

def WeylBound (k : ℕ) (σ δ C : ℝ) : Prop :=
  ∀ (P q : ℕ) (a : ℤ) (α : ℝ), 1 ≤ P → 1 ≤ q → IsCoprime a (q:ℤ) →
    |α - a/q| ≤ 1/(q:ℝ)^2 →
      ‖∑ n ∈ Icc 1 P, term k α n‖ ≤ C * weylSize k σ δ P q

def Admissible (k : ℕ) (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ WeylBound k σ δ C

variable {k P q : ℕ} {σ δ C α : ℝ} {a : ℤ}

theorem classical_admissible (hk : 3 ≤ k) : Admissible k ((2:ℝ)^(1-(k:ℝ))) := by
  refine ⟨by positivity,fun δ hd => ?_⟩
  obtain ⟨C,hC,h,_⟩ := exists_weyl_inequality (k:=k) (by omega) hd
  refine ⟨C,hC,?_⟩
  intro P q a α hP hq ha hα
  simpa only [weylSum_def,term,mul_assoc,weylSize]
    using h P q a α hP hq ha hα

lemma weyl_mono (hk : 0 < k) (hs : 0 < σ) (hs' : (k:ℝ)*σ ≤ 1) (hd : 0 ≤ δ)
    {x y d : ℝ} (hx : 0 < x) (hy : x ≤ y) (hq : 0 < d) :
    weylSize k σ δ x d ≤ weylSize k σ δ y d := by
  have factor (t : ℝ) (ht : 0 < t) :
      weylSize k σ δ t d = t^(1+δ-k*σ) * (t^k/d + t^(k-1) + d)^σ := by
    have he : t^k/d + t^(k-1) + d = t^k * (d⁻¹ + t⁻¹ + d/t^k) := by
      have h : t^k = t^(k-1)*t := by rw [← pow_succ,Nat.sub_add_cancel hk]
      rw [h]
      field_simp
    rw [weylSize,he,mul_rpow (by positivity) (by positivity),← mul_assoc,
      ← Real.rpow_natCast_mul ht.le,← Real.rpow_add ht,sub_add_cancel]
  have hy0 := hx.trans_le hy
  have hu : 0 ≤ 1+δ-k*σ := by linarith
  rw [factor x hx,factor y hy0]
  gcongr

lemma sum_term_eq (f : ℕ → ℂ) (P : ℕ) :
    ∑ n ∈ Icc 1 P, f n = partialSum (fun n => f (n+1)) P := by
  have he : Icc 1 P = Ico 1 (P+1) := by ext n; simp
  rw [he,sum_Ico_eq_sum_range,partialSum,Nat.add_sub_cancel]
  exact sum_congr rfl fun n _ => by rw [Nat.add_comm]

lemma WeylBound.partial (h : WeylBound k σ δ C)
    (hk : 0 < k) (hs : 0 < σ) (hs' : (k:ℝ)*σ ≤ 1) (hd : 0 < δ) (hC : 0 < C)
    (hP : 0 < P) (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hα : |α-a/q| ≤ 1/(q:ℝ)^2) :
    ∀ n ≤ P, ‖partialSum (fun i => term k α (i+1)) n‖ ≤ C * weylSize k σ δ P q := by
  intro n hn
  by_cases hn' : n = 0
  · simp only [hn',partialSum,range_zero,sum_empty,norm_zero]
    unfold weylSize
    positivity
  rw [← sum_term_eq]
  exact (h n q a α (Nat.pos_of_ne_zero hn') hq ha hα).trans
    (mul_le_mul_of_nonneg_left (weyl_mono hk hs hs' hd.le
      (by exact_mod_cast Nat.pos_of_ne_zero hn') (by exact_mod_cast hn) (by positivity)) hC.le)

lemma weyl_diagonal (hk : 2 ≤ k) (hs : 0 < σ) {x : ℝ} (hx : 1 ≤ x) :
    weylSize k σ δ x x ≤ 3^σ * x^(1-σ+δ) := by
  have hx0 := zero_lt_one.trans_le hx
  have he : x/x^k ≤ x⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) hx0,one_mul,← sq]
    exact pow_le_pow_right₀ hx hk
  calc
    _ ≤ x^(1+δ)*(3*x⁻¹)^σ := by unfold weylSize; gcongr; linarith
    _ = _ := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity),
        ← rpow_neg_one x,← rpow_mul hx0.le,
        show 1-σ+δ = (1+δ)+(-1)*σ by ring,rpow_add hx0 (1+δ)]
      ring

lemma WeylBound.rational (h : WeylBound k σ δ C)
    (hk : 2 ≤ k) (hs : 0 < σ) (hs' : (k:ℝ)*σ ≤ 1) (hd : 0 < δ) (hC : 0 < C)
    (hq : 0 < q) (ha : IsCoprime a (q:ℤ)) :
    ∀ n ≤ q, ‖partialSum (term k (a/q)) n‖ ≤ 1 + C * (3^σ * (q:ℝ)^(1-σ+δ)) := by
  have hp := h.partial (by omega) hs hs' hd hC hq hq ha
    (show |(a:ℝ)/q-a/q| ≤ 1/(q:ℝ)^2 by rw [sub_self,abs_zero]; positivity)
  intro n hn
  cases n with
  | zero => simp only [partialSum,range_zero,sum_empty,norm_zero]; positivity
  | succ n =>
    rw [partialSum,sum_range_succ',add_comm]
    apply (norm_add_le _ _).trans
    rw [term,norm_stdExp]
    exact add_le_add le_rfl ((hp n (by omega)).trans (mul_le_mul_of_nonneg_left
      (weyl_diagonal hk hs (by exact_mod_cast hq)) hC.le))

lemma WeylBound.smooth (h : WeylBound k σ δ C)
    (hk : 0 < k) (hs : 0 < σ) (hs' : (k:ℝ)*σ ≤ 1) (hd : 0 < δ) (hC : 0 < C)
    (hP : 0 < P) (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hα : |α-a/q| ≤ 1/(q:ℝ)^2) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖weighted k P ρ α‖ ≤ C * weylSize k σ δ P q := by
  refine abel_decreasing (g:=fun i : ℕ => exp (-ρ*((i:ℝ)+1)^k))
    (h.partial hk hs hs' hd hC hP hq ha hα) ?_ (exp_pos _).le ?_
  · intro i j hij
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    gcongr
  · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

end OddPowers
