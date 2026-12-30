import FunctionFieldSarkozy.Fourier

/-! Section 4. Normalization and the deduction of the upper bound. -/
namespace FunctionFieldSarkozy
open Polynomial Finset Filter
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N : ℕ} {ψ : AddChar K ℂ}

def cosineSum (ψ : AddChar K ℂ) (w : K[X] → ℝ) (g : Frequencies K N) :=
  ∑ d ∈ box K N, w d * (phase ψ d g).re

@[simp] theorem cosine_zero (ψ : AddChar K ℂ) (w : K[X] → ℝ) :
    cosineSum ψ w (0 : Frequencies K N) = ∑ d ∈ box K N, w d := by simp [cosineSum]

def Supported (w : K[X] → ℝ) : Prop := ∀ d, w d ≠ 0 → Irreducible (d+1)

/-- The three properties required of T in Proposition 4.1. -/
structure Witness (ψ : AddChar K ℂ) (N : ℕ) (a : ℝ) (w : K[X] → ℝ) : Prop where
  support : Supported w
  normalized : a + cosineSum ψ w (0 : Frequencies K N) = 1
  nonneg : ∀ g : Frequencies K N, 0 ≤ a + cosineSum ψ w g
  positive : 0 < a

def Proposition41 (ψ : AddChar K ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∃ a w, Witness ψ N a w ∧ a ≤ C * (Fintype.card K : ℝ)^((N:ℝ)*(-(1/12:ℝ)+ε))

def Proposition42 (ψ : AddChar K ℂ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/12 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∃ w : K[X] → ℝ, Supported w ∧
      (∀ g : Frequencies K N, -((Fintype.card K : ℝ)^N /
        (Fintype.card K : ℝ)^((N:ℝ)*(1/12-η))) ≤ cosineSum ψ w g) ∧
      c * (Fintype.card K : ℝ)^N ≤ ∑ d ∈ box K N, w d

theorem normalize_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {w : K[X] → ℝ} (hw : Supported w) (h : ∀ g : Frequencies K N, -a ≤ cosineSum ψ w g)
    (hm : b ≤ ∑ d ∈ box K N, w d) :
    ∃ t v, Witness ψ N t v ∧ t ≤ a / b := by
  let B := a + ∑ d ∈ box K N, w d
  have hb' : b ≤ B := hm.trans (le_add_of_nonneg_left ha.le)
  have hp := hb.trans_le hb'
  let v := fun d => w d / B
  have he (g : Frequencies K N) : cosineSum ψ v g = cosineSum ψ w g / B := by
    simp only [cosineSum,v,div_mul_eq_mul_div,← sum_div]
  refine ⟨a/B,v,⟨?_,?_,?_,by positivity⟩,div_le_div_of_nonneg_left ha.le hb hb'⟩
  · intro d hd
    exact hw _ (fun h₀ => hd (by simp [v,h₀]))
  · rw [he,cosine_zero,← add_div]
    exact div_self hp.ne'
  · intro g
    rw [he,← add_div]
    exact div_nonneg (by linarith [h g]) hp.le

theorem proposition41_of_42 (h : Proposition42 ψ) : Proposition41 ψ := by
  intro ε hε
  let η := min ε (1/24)
  have hη : 0 < η := lt_min hε (by norm_num)
  obtain ⟨c,hc,he⟩ := h η hη (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  let q := (Fintype.card K:ℝ)
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have hq' : 0 < q := by linarith
  refine ⟨1/c,by positivity,?_⟩
  filter_upwards [he] with N hN
  obtain ⟨w,hw,hg,hm⟩ := hN
  obtain ⟨t,v,hv,ht⟩ := normalize_weight (by positivity) (by positivity) hw hg hm
  refine ⟨t,v,hv,ht.trans ?_⟩
  calc
    _ = 1/c * q^((N:ℝ)*(-(1/12:ℝ)+η)) := by
      rw [show (N:ℝ)*(-(1/12:ℝ)+η) = -((N:ℝ)*(1/12-η)) by ring,Real.rpow_neg hq'.le]
      unfold q
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left _ _)) (Nat.cast_nonneg _)))
      (by positivity)

theorem card_bound (hψ : ψ.IsPrimitive) {A : Finset K[X]} (ha : Bounded N A) (hf : Avoids A)
    {a : ℝ} {w : K[X] → ℝ} (hw : Witness ψ N a w) :
    (A.card:ℝ) ≤ (Fintype.card K:ℝ)^(N+1) * a := by
  let q := (Fintype.card K:ℝ)^(N+1)
  let W (g : Frequencies K N) := Complex.normSq (indicatorSum ψ A g)
  have hdiag : ∑ g, W g = q * A.card := by
    have h := pair_identity hψ ha (d:=0) (by simp)
    simpa [W,q,sub_eq_zero,mul_comm] using h
  have hzero (d : K[X]) (hd : d ∈ box K N) :
      ∑ g, w d * (phase ψ d g).re * W g = 0 := by
    by_cases hz : w d = 0
    · simp [hz]
    simp only [mul_assoc,← mul_sum,W]
    rw [pair_identity hψ ha (mem_box.mp hd)]
    have hne (x : K[X]) (hx : x ∈ A) (y : K[X]) (hy : y ∈ A) : d+x-y ≠ 0 := by
      intro h
      have he : y-x=d := by linear_combination -h
      apply hf y hy x hx
      rw [he]
      exact hw.support d hz
    rw [sum_eq_zero (fun x hx => sum_eq_zero (fun y hy => if_neg (hne x hx y hy))),mul_zero]
  let S (g : Frequencies K N) := (a + cosineSum ψ w g) * W g
  have hS : ∑ g, S g = a * (q * A.card) := by
    simp only [S,add_mul,sum_add_distrib,← mul_sum,hdiag,cosineSum,sum_mul]
    rw [sum_comm (s := univ) (t := box K N),sum_eq_zero hzero,add_zero]
  have hle : S 0 ≤ ∑ g, S g := single_le_sum (fun g _ => mul_nonneg (hw.nonneg g)
    (Complex.normSq_nonneg _)) (mem_univ _)
  have h0 : S 0 = (A.card:ℝ) * A.card := by
    unfold S
    rw [hw.normalized,one_mul]
    simp [W,indicatorSum,Complex.normSq_natCast]
  rw [h0,hS] at hle
  by_cases h : A.card = 0
  · rw [h,Nat.cast_zero]
    exact mul_nonneg (by positivity) hw.positive.le
  apply le_of_mul_le_mul_right _ (by exact_mod_cast Nat.pos_of_ne_zero h : 0 < (A.card:ℝ))
  exact hle.trans_eq (by unfold q; ring)

theorem theorem_1_upper_of_41 (hψ : ψ.IsPrimitive) (h : Proposition41 ψ) : Upper K := by
  intro ε hε
  obtain ⟨C,hC,he⟩ := h ε hε
  let q := (Fintype.card K:ℝ)
  have hq : 1 ≤ q := by unfold q; exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos)
  have hp : 0 < q := by linarith
  refine ⟨q*C,by positivity,?_⟩
  filter_upwards [he] with N hN
  obtain ⟨a,w,hw,ha⟩ := hN
  intro A hb hf
  apply (card_bound hψ hb hf hw).trans
  calc
    _ ≤ q^(N+1) * (C*q^((N:ℝ)*(-(1/12:ℝ)+ε))) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = q*C * q^((N:ℝ)*(11/12+ε)) := by
      rw [pow_succ,← Real.rpow_natCast q N,
        show (N:ℝ)*(11/12+ε) = N + (N:ℝ)*(-(1/12:ℝ)+ε) by ring,Real.rpow_add hp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq
      (by nlinarith)) (by positivity)

theorem theorem_1_upper_of_42 (hψ : ψ.IsPrimitive) (h : Proposition42 ψ) : Upper K :=
  theorem_1_upper_of_41 hψ (proposition41_of_42 h)
end
end FunctionFieldSarkozy
