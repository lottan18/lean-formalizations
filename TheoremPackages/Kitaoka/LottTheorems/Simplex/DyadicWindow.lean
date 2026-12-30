import LottTheorems.Simplex.NearExact
import LottTheorems.Simplex.PowerSaving

/-! Passing from a lower bound near the midpoint to the actual integer dyadic
window. All endpoint and floor losses are retained. -/
namespace LottTheorems.Simplex
open Finset Filter
noncomputable section
variable {K d B N : ℕ}

theorem midpoint_window {a : ℝ} (ha : 0 < a) (hB : 1 < B) :
    ∃ b > (0:ℝ), ∀ᶠ N : ℕ in atTop, 0 < N/B ∧
    ∃ J : Finset ℕ, J ⊆ Ico ((N/B)^2) (2*(N/B)^2) ∧
      b*(↑(N/B:ℕ):ℝ)^2 ≤ (J.card:ℝ) ∧
      ∀ n ∈ J, |(n:ℝ)/(N:ℝ)^2 - (3:ℝ)/(2*(B:ℝ)^2)| ≤ a := by
  have hb : 0 < B := by omega
  have hb' : 0 < (B:ℝ) := by positivity
  let s := (3:ℝ)/(2*(B:ℝ)^2)
  let η := min a (1/(10*(B:ℝ)^2))
  have hη : 0 < η := lt_min ha (by positivity)
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨η/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (10*B), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2/η))] with N hN hNη
  let R := N/B
  have hR : 10 ≤ R := (Nat.le_div_iff_mul_le hb).mpr hN
  have hn : 0 < N := by omega
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hsmall : (R:ℝ) ≤ N := Nat.cast_le.mpr (Nat.div_le_self _ _)
  have hlow : (B:ℝ)*R ≤ N := by exact_mod_cast Nat.mul_div_le N B
  have hhigh : 10*(N:ℝ) ≤ 11*(B:ℝ)*R := by
    have h₁ := Nat.div_add_mod N B
    have h₂ := Nat.mod_lt N hb
    have h₃ := Nat.mul_le_mul_left B hR
    exact_mod_cast (show 10*N ≤ 11*B*R by dsimp [R] at *; nlinarith)
  have lo : (R:ℝ)^2 ≤ s*(N:ℝ)^2 := by
    dsimp [s]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by positivity) hlow 2]
  have hi : (s+η)*(N:ℝ)^2 ≤ 2*(R:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (show η ≤ 1/(10*(B:ℝ)^2) from min_le_right _ _)) (sq_nonneg _)).trans
    dsimp [s]
    field_simp
    nlinarith [pow_le_pow_left₀ (by positivity) hhigh 2,sq_nonneg ((B:ℝ)*R)]
  let x := s*(N:ℝ)^2
  let y := (s+η)*(N:ℝ)^2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxy : x ≤ y := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη.le) (sq_nonneg _)
  have hceil : ⌈x⌉₊ ≤ ⌈y⌉₊ := Nat.ceil_mono hxy
  have hxl : R^2 ≤ ⌈x⌉₊ := by exact_mod_cast lo.trans (Nat.le_ceil x)
  have hyu : ⌈y⌉₊ ≤ 2*R^2 := Nat.ceil_le.mpr (by push_cast; exact hi)
  refine ⟨by change 0 < R; omega, Ico ⌈x⌉₊ ⌈y⌉₊, Ico_subset_Ico hxl hyu, ?_, ?_⟩
  · rw [Nat.card_Ico,Nat.cast_sub hceil]
    have h2 := (div_le_iff₀ hη).mp (le_trans hNη (by nlinarith : (N:ℝ) ≤ (N:ℝ)^2))
    have hx' := Nat.ceil_lt_add_one hx
    have hy' := Nat.le_ceil y
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsmall 2)
      (by positivity : 0 ≤ η/2)).trans
    dsimp [x,y] at hx' hy' ⊢
    linarith
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
    have hl : x ≤ (n:ℝ) := (Nat.le_ceil x).trans (Nat.cast_le.mpr h₁)
    have hu : (n:ℝ) < y := Nat.lt_ceil.mp h₂
    have hl' : s ≤ (n:ℝ)/(N:ℝ)^2 := (le_div_iff₀ (by positivity)).mpr hl
    have hu' : (n:ℝ)/(N:ℝ)^2 < s+η := (div_lt_iff₀ (by positivity)).mpr hu
    change |(n:ℝ)/(N:ℝ)^2 - s| ≤ a
    rw [abs_of_nonneg (sub_nonneg.mpr hl')]
    linarith [show η ≤ a from min_le_left _ _]

theorem full_count_of_interior {Δ : Fin K → Point d} (h : InteriorCounts Δ) :
    ∃ B : ℕ, 1 < B ∧ ∃ b > (0:ℝ), ∀ᶠ N : ℕ in atTop, 0 < N/B ∧
      b*(N:ℝ)^(countExponent K d) ≤ weightedCount Δ N (N/B) (fun _ _ => 1) := by
  obtain ⟨B,hB,a,c,ha,hc,hi⟩ := h
  obtain ⟨b,hb,hw⟩ := midpoint_window ha hB
  refine ⟨B,hB,b*c,mul_pos hb hc,?_⟩
  filter_upwards [hi,hw] with N hN hwN
  obtain ⟨hR,J,hsub,hcard,hJ⟩ := hwN
  refine ⟨hR,?_⟩
  rw [weightedCount_one, le_div_iff₀ (by positivity)]
  calc
    _ = (b*(↑(N/B:ℕ):ℝ)^2) * (c*(N:ℝ)^(countExponent K d)) := by ring
    _ ≤ (J.card:ℝ) * (c*(N:ℝ)^(countExponent K d)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _n ∈ J, c*(N:ℝ)^(countExponent K d) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ J, ((configurationTuples Δ N n).card:ℝ) := sum_le_sum fun n hn => hN n (hJ n hn)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

end
end LottTheorems.Simplex
