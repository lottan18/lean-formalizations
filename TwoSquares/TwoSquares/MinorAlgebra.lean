import TwoSquares.Arcs
import TwoSquares.SecondMoment

/-! # Explicit algebra for the finite minor-arc bound -/
noncomputable section
namespace TwoSquares.Minor
open Real Filter

theorem spacing_scale {K V H E q R : ℝ} (hH : 1 ≤ H) (hE : 1 ≤ E) (hR : 1 ≤ R)
    (hRH : R ≤ H) (hk : 0 ≤ K) (hk' : K ≤ 2*H) (hv : 0 ≤ V) (hv' : V ≤ H*E)
    (hql : R ≤ q) (hqu : q ≤ H^4/R) (hlog : log q ≤ E) :
    (K^2/q+1)*(3*V^2+q*(1+log q)) ≤ 25 * H^4*E^2/R := by
  have hp : 0 < H := by linarith
  have he : 0 < E := by linarith
  have hr : 0 < R := by linarith
  have hq : 0 < q := by linarith
  have hl : 0 ≤ log q := log_nonneg (hR.trans hql)
  have h1 : R ≤ H^2 := by nlinarith
  have h2 : E ≤ E^2 := by nlinarith
  calc
    _ ≤ ((2*H)^2/q+1)*(3*(H*E)^2+q*(2*E)) := by
      have hl' : 1 + log q ≤ 2*E := by linarith
      gcongr
    _ = 12*H^4*E^2/q + 8*H^2*E + 3*H^2*E^2 + 2*q*E := by field_simp; ring
    _ ≤ 12*H^4*E^2/R + 8*H^4*E^2/R + 3*H^4*E^2/R + 2*(H^4/R)*E^2 := by
      have ha : H^2*E ≤ H^4*E^2/R := by
        rw [le_div_iff₀ hr]
        calc
          _ ≤ H^2*E^2*H^2 := by gcongr
          _ = _ := by ring
      have hb : H^2*E^2 ≤ H^4*E^2/R := by
        rw [le_div_iff₀ hr]
        calc
          _ ≤ H^2*E^2*H^2 := by gcongr
          _ = _ := by ring
      have hc : 12*H^4*E^2/q ≤ 12*H^4*E^2/R := by gcongr
      have hd : 2*q*E ≤ 2*(H^4/R)*E^2 := by gcongr
      simp only [div_eq_mul_inv] at ha hb hc hd ⊢
      linarith
    _ = _ := by ring

theorem total_scale {S T D F A H E R V : ℝ} (hH : 1 ≤ H) (hE : 1 ≤ E) (hR : 1 ≤ R)
    (hRH : R ≤ H) (hs : 0 ≤ S) (hs' : S ≤ 2*H) (ht : T ≤ 2*H*E)
    (hd : 0 ≤ D) (hd' : D ≤ E) (hf' : F ≤ E)
    (ha : 0 ≤ A) (ha' : A ≤ 25 * H^4*E^2/R) (hv : 0 ≤ V) (hv' : V ≤ H*E) :
    T + 2*F * (S * ((E/H)^2*V^2) + 2*D*(E/H)^2 * A) ≤ 121 * H^2 * E^6 / R := by
  have hp : 0 < H := by linarith
  have he : 0 < E := by linarith
  have hr : 0 < R := by linarith
  calc
    _ ≤ 2*H*E + 2*E * (2*H * ((E/H)^2*(H*E)^2) + 2*E*(E/H)^2 * (25 * H^4*E^2/R)) := by
      gcongr
    _ = 2*H*E + 4*H*E^5 + 100*H^2*E^6/R := by field_simp; ring
    _ ≤ _ := by
      have hm : H*E^5 ≤ H^2*E^6/R := by
        rw [le_div_iff₀ hr]
        calc
          _ ≤ H*E^6*H := by gcongr; norm_num
          _ = _ := by ring
      have hh : H*E ≤ H*E^5 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ hE (by norm_num)) hp.le
      simp only [div_eq_mul_inv] at hm ⊢
      linarith [show 0 ≤ H*E by positivity]

theorem divisor_eventually {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ H : ℝ in atTop, ∀ K : ℕ, (K : ℝ) ≤ H^2 → divisorLoss K (τ/8) ≤ H^τ := by
  have hd : 0 < τ / 8 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < τ/2)).eventually_ge_atTop
      (Nat.divisorRpowBoundConst (τ/8))] with H hh he
  have hp : 0 < H := by linarith
  intro K hk
  unfold divisorLoss
  have hc := Nat.divisorRpowBoundConst_pos hd
  calc
    _ ≤ H^(τ/2) * ((H^2)^2)^(τ/8) := by gcongr
    _ = H^τ := by
      rw [← pow_mul, ← Real.rpow_natCast_mul hp.le, ← Real.rpow_add hp]
      congr 1
      push_cast
      ring

theorem log_eventually {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ H : ℝ in atTop, ∀ q : ℝ, 1 ≤ q → q ≤ H^4 → log q ≤ H^τ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_atTop ht).bound (by norm_num : (0:ℝ) < 1/4)] with H hh he
  intro q hq hq'
  simp only [norm_eq_abs, abs_of_nonneg (log_nonneg hh),
    abs_of_nonneg (by positivity : 0 ≤ H^τ)] at he
  apply (log_le_log (by linarith : 0 < q) hq').trans
  rw [log_pow]
  push_cast
  linarith

end TwoSquares.Minor
