import TwoSquares.ResidueGrid

noncomputable section
namespace TwoSquares.Paper
open Real MeasureTheory Finset Profile
open scoped ContDiff

def coord (u : Profile) (t y x : ℝ) := slice (fun x => (u.U x:ℂ)) (-1/2) t y x

def step (q : ℕ) (H t : ℝ) := (q:ℝ) / H * (1+|t|)

theorem step_nonneg {H : ℝ} (h : 0 < H) (q : ℕ) (t : ℝ) : 0 ≤ step q H t := by
  unfold step
  positivity

theorem coord_support (u : Profile) (t y x : ℝ) (h : coord u t y x ≠ 0) :
    x ∈ Set.Icc 1 2 := by
  apply u.support
  intro he
  simp [coord,slice,he] at h

theorem coord_integrable (u : Profile) (t y : ℝ) : Integrable (coord u t y) := by
  have hc : Continuous (coord u t y) :=
    (Complex.continuous_ofReal.comp u.cont).mul
      (Continuous.cpow (by unfold base; fun_prop) continuous_const (base_slit t y))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc fun x hx =>
    by_contra fun h => hx (coord_support u t y x h))

theorem coord_zero (u : Profile) (y x : ℝ) : coord u 0 y x = u.U x := by
  simp [coord,slice,base]

def LineBound (u : Profile) (n : ℕ) (L : ℝ) : Prop :=
  ∀ {H : ℝ}, 0 < H → ∀ {q s : ℕ}, s < q → ∀ t y : ℝ,
    ‖((q/H:ℝ):ℂ) * (∑ v ∈ cell H q s, coord u t y (v/H)) -
      ∫ x, coord u t y x‖ ≤ L * step q H t ^ n

theorem line_bound {u : Profile} (hu : ContDiff ℝ ∞ u.U) {n : ℕ} (hn : 1 < n) :
    ∃ L : ℝ, 0 ≤ L ∧ LineBound u n L := by
  let f := fun x => (u.U x:ℂ)
  have hs : ContDiff ℝ ∞ f := smooth_cast.comp hu
  have hc : HasCompactSupport f := HasCompactSupport.intro (K:=Set.Icc 1 2) isCompact_Icc
    fun x hx => by simp [f, not_not.mp (mt (u.support x) hx)]
  obtain ⟨C,hC,h⟩ := uniform_cost n f hs hc (-1/2) (by norm_num)
  refine ⟨C * budget n, mul_nonneg hC (budget_nonneg n), ?_⟩
  intro H hH q s hsq t y
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [← grid_sum hH hsq _ (coord_support u t y)]
  exact (line_error (slice_compact hc _ _ _) (slice_smooth hs _ _ _) hn
    (h t y) (div_pos hq hH) (s/q)).trans_eq (by unfold step; rw [mul_pow]; ring)

def mass (u : Profile) : ℝ := ∫ x, u.U x

theorem mass_nonneg (u : Profile) : 0 ≤ mass u := integral_nonneg u.nonneg

theorem cell_mass {u : Profile} {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (hb : LineBound u n L)
    {H : ℝ} (hH : 0 < H) {q s : ℕ} (hs : s < q) (hsmall : (q:ℝ) ≤ H) :
    (q/H:ℝ) * ∑ v ∈ cell H q s, u.U (v/H) ≤ mass u + L := by
  have h := hb hH hs 0 0
  simp only [coord_zero, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    integral_complex_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    step, abs_zero, add_zero, mul_one] at h
  have ht : (q/H:ℝ)^n ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hH).mpr hsmall)
  have he := (abs_le.mp h).2.trans (mul_le_of_le_one_right hL ht)
  unfold mass
  linarith

end TwoSquares.Paper
