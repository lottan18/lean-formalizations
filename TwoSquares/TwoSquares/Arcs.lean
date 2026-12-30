import TwoSquares.Sampling
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # Dirichlet dissection, major arc sign, and exponent bookkeeping -/
noncomputable section
namespace TwoSquares
open Filter Real

def numerator (r : ℚ) := (r.num : ZMod r.den).val

/-- The reduced numerator, taken in the canonical residue class.
Adapted from the author's earlier Squares.Dirichlet development. -/
theorem numerator_coprime (r : ℚ) : r.den.Coprime (numerator r) := by
  have : NeZero r.den := ⟨r.den_nz⟩
  have hcop : IsCoprime r.num (r.den : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)
  have hunit : IsUnit (r.num : ZMod r.den) := by
    have hm := hcop.map (Int.castRingHom (ZMod r.den))
    exact isCoprime_zero_right.mp (by simpa using hm)
  apply Nat.Coprime.symm
  apply (ZMod.isUnit_iff_coprime _ _).mp
  simpa only [numerator, ZMod.natCast_zmod_val] using hunit

def Q (H σ : ℝ) := H ^ (1 - 4*σ)

def Close (H σ θ : ℝ) (r : ℚ) : Prop := |θ - r| ≤ Q H σ / (r.den * H^4)

def Major (H σ θ : ℝ) : Prop := ∃ r : ℚ, (r.den : ℝ) ≤ Q H σ ∧ Close H σ θ r

theorem height_ge {H σ : ℝ} (hh : 1 ≤ H) (hs : 0 < σ) :
    1 ≤ H^4 / Q H σ := by
  have hp : 0 < H := by linarith
  rw [Q, le_div_iff₀ (by positivity), one_mul, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num; linarith)

/-- The denominator lemma on the complementary arcs. -/
theorem minor_denominator {H σ θ : ℝ} (hh : 1 ≤ H) (hs : 0 < σ) (h : ¬ Major H σ θ) :
    ∃ r : ℚ, Q H σ < r.den ∧ (r.den : ℝ) ≤ H^4 / Q H σ ∧ Close H σ θ r ∧
      |θ - r| ≤ 1 / (r.den : ℝ)^2 := by
  let X := H^4 / Q H σ
  have hx : 1 ≤ X := height_ge hh hs
  have hp : 0 < H := by linarith
  have hQ : 0 < Q H σ := by unfold Q; positivity
  obtain ⟨r, hr, hd⟩ := Real.exists_rat_abs_sub_le_and_den_le θ (Nat.floor_pos.mpr hx)
  have hd' : (r.den : ℝ) ≤ X := (Nat.cast_le.mpr hd).trans (Nat.floor_le (by linarith))
  have hd0 : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have he : |θ - r| ≤ 1 / (X * r.den) := by
    apply hr.trans
    gcongr
    exact (Nat.lt_floor_add_one _).le
  have hc : Close H σ θ r := by
    unfold Close
    apply he.trans_eq
    unfold X
    field_simp
  refine ⟨r, lt_of_not_ge (fun hw ↦ h ⟨r, hw, hc⟩), hd', hc, he.trans ?_⟩
  rw [sq]
  gcongr

theorem major_size {H σ θ : ℝ} {r : ℚ} (hh : 1 ≤ H)
    (hd : (r.den : ℝ) ≤ Q H σ) (hc : Close H σ θ r) :
    (r.den : ℝ) * (1 + |θ - r| * H^4) / H ≤ 2 * H ^ (-4*σ) := by
  have hp : 0 < H := by linarith
  have hd0 : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have he := (le_div_iff₀ (by positivity : 0 < (r.den : ℝ) * H^4)).mp hc
  have hscale : Q H σ = H * H ^ (-4*σ) := by
    rw [Q, show (1 : ℝ) - 4*σ = 1 + -4*σ by ring, Real.rpow_add hp, Real.rpow_one]
  rw [div_le_iff₀ hp]
  rw [hscale] at hd he
  linarith

namespace Profile
variable (u : Profile)

/-- Real part of the Poisson remainder estimate on major arcs. -/
def MajorEstimate : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < 1/4 → ∀ J : ℕ, 1 ≤ J → ∃ A : ℝ, 0 < A ∧
    ∀ᶠ H : ℝ in atTop, ∀ θ : ℝ, ∀ r : ℚ, (r.den : ℝ) ≤ Q H σ → Close H σ θ r →
      |u.F H θ - (Local.C r.den (numerator r) * u.W ((θ - r) * H^4)).re| ≤
        A * ((r.den : ℝ) * (1 + |θ - r| * H^4) / H)^J

/-- Minor arc estimate in the rational form used in Section 6. -/
def MinorEstimate : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < 1/4 → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ H : ℝ in atTop, ∀ θ : ℝ, ∀ r : ℚ,
      Q H σ < r.den → (r.den : ℝ) ≤ H^4 / Q H σ → Close H σ θ r →
      |θ - r| ≤ 1 / (r.den : ℝ)^2 → |u.F H θ| ≤ B * H ^ (-(1/2 : ℝ) + 2*σ + ε)

theorem major_lower (h : u.MajorEstimate) {σ : ℝ} (hs : 0 < σ) (hs' : σ < 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℝ in atTop, ∀ θ : ℝ, Major H σ θ →
      -(C * H^(-(1/2 : ℝ))) ≤ u.F H θ := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / (8*σ))
  have hj : 1 ≤ J := by
    have hjpos : (0 : ℝ) < J := lt_trans (by positivity) hJ
    exact_mod_cast hjpos
  obtain ⟨A, ha, he⟩ := h σ hs hs' J hj
  refine ⟨A*2^J, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), he] with H hh hh'
  intro θ hm
  obtain ⟨r, hd, hc⟩ := hm
  have hp : 0 < H := by linarith
  have hpow : (H^(-4*σ))^J ≤ H^(-(1/2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hh (by
      linarith [(div_lt_iff₀ (by positivity : 0 < 8*σ)).mp hJ])
  have hb : A * ((r.den : ℝ) * (1 + |θ - r| * H^4) / H)^J ≤ A*2^J * H^(-(1/2 : ℝ)) := by
    have hs0 := major_size hh hd hc
    calc
      _ ≤ A * (2 * H ^ (-4*σ))^J := by gcongr
      _ ≤ _ := by rw [mul_pow, ← mul_assoc]; gcongr
  linarith [(abs_le.mp ((hh' θ r hd hc).trans hb)).1,
    u.major_term_nonneg r.pos (numerator_coprime r) ((θ - r)*H^4)]

theorem fourierBound_of_arcs (hmaj : u.MajorEstimate) (hmin : u.MinorEstimate) :
    u.FourierBound := by
  intro δ hd
  let σ := min (δ/8) (1/8)
  have hs : 0 < σ := lt_min (by positivity) (by norm_num)
  have hs1 : σ ≤ δ/8 := min_le_left _ _
  have hs' : σ < 1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨A, ha, he⟩ := u.major_lower hmaj hs hs'
  obtain ⟨B, hb, hi⟩ := hmin σ hs hs' (δ/2) (by positivity)
  refine ⟨max A B, lt_of_lt_of_le ha (le_max_left _ _), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), he, hi] with H hh h₁ h₂
  intro θ
  by_cases hm : Major H σ θ
  · apply le_trans _ (h₁ θ hm)
    exact neg_le_neg (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hh (by linarith)) (by positivity)
      (ha.le.trans (le_max_left _ _)))
  · obtain ⟨r, hl, hu, hc, hr⟩ := minor_denominator hh hs hm
    apply le_trans _ (abs_le.mp (h₂ θ r hl hu hc hr)).1
    exact neg_le_neg (mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le hh (by linarith)) (by positivity)
      (hb.le.trans (le_max_right _ _)))

theorem main_of_arcs (hmaj : u.MajorEstimate) (hmin : u.MinorEstimate) :
    PowerSaving ∧ Sarkozy := by
  have hw := u.powerSaving_of_fourierBound (u.fourierBound_of_arcs hmaj hmin)
  exact ⟨hw, sarkozy_of_powerSaving hw⟩

end Profile
end TwoSquares
