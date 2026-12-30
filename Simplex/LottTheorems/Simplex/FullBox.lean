import LottTheorems.Simplex.CountLower
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lemma 5.1 in the normalization of §9. Choose σ=1/B, with B depending
only on the fixed simplex. Then R=floor(σ N) is the integer quotient N/B. -/
namespace LottTheorems.Simplex

theorem simplex_box_exponent (k d : ℕ) (hd : k+1 ≤ d) :
    (k+1)*d - 2*(k+1).choose 2 = d+k*(d-(k+1)) := by
  have h := Nat.add_one_mul_choose_eq k 1
  simp only [Nat.choose_one_right] at h
  rw [show 2*(k+1).choose 2 = (k+1)*k by linarith]
  have he : (k+1)*d = (d+k*(d-(k+1)))+(k+1)*k := by
    calc
      _ = d+k*((d-(k+1))+(k+1)) := by rw [Nat.sub_add_cancel hd]; ring
      _ = _ := by ring
  rw [he, Nat.add_sub_cancel]

/-- The full-box input to the least-counterexample argument for a single fixed radius rule. -/
theorem fullBoxPower_of_kitaoka {k d : ℕ} (Δ : Fin (k+1) → Point d) (hd : k+1 ≤ d)
    (hK : KitaokaLowerBound Δ) (Bmin : ℕ) :
    ∃ B Nb : ℕ, 1 < B ∧ Bmin ≤ B ∧ ∃ b : ℝ, 0 < b ∧ ∀ N > Nb, 0 < N/B ∧
      b*(N:ℝ)^((k+1)*d-2*(k+1).choose 2) ≤ weightedCount Δ N (N/B) (fun _ _ => 1) := by
  obtain ⟨c,hc,D,n₀,hmodel⟩ := weightedCount_one_lower_of_kitaoka Δ hK
  let B := 4*D+Bmin+2
  let E := k*(d-(k+1))
  have hB : 1 < B := by dsimp [B]; omega
  have hB' : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  refine ⟨B,(n₀+2)*B,hB,(by dsimp [B]; omega),c/(2*(B:ℝ))^E,by positivity,?_⟩
  intro N hN
  let R := N/B
  have hr : n₀+2 ≤ R := (Nat.le_div_iff_mul_le (by omega : 0 < B)).mpr hN.le
  have hr1 : 1 ≤ R := by omega
  refine ⟨hr1,?_⟩
  have hBD : 4*D ≤ B := by dsimp [B]; omega
  have hDR : 4*D*R ≤ N := (Nat.mul_le_mul_right R hBD).trans (by simpa [R,mul_comm] using Nat.div_mul_le_self N B)
  have hr2 : n₀ ≤ R^2 := calc
    n₀ ≤ R := by omega
    _ = 1*R := by simp
    _ ≤ R*R := Nat.mul_le_mul_right R hr1
    _ = R^2 := by ring
  have m := hmodel N R hr1 hr2 hDR
  have hre := Nat.div_add_mod N B
  have hrem := Nat.mod_lt N (by omega : 0 < B)
  have hBR := Nat.mul_le_mul_left B hr1
  have hnr : N ≤ 2*B*R := by dsimp [R] at *; nlinarith
  have hratio : (N:ℝ)/(2*(B:ℝ)) ≤ R :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast (show N ≤ R*(2*B) by simpa [mul_comm] using hnr))
  rw [simplex_box_exponent _ _ hd, pow_add]
  calc
    _ = c*(N:ℝ)^d*((N:ℝ)/(2*B))^E := by rw [div_pow]; ring
    _ ≤ c*(N:ℝ)^d*(R:ℝ)^E := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hratio _) (by positivity)
    _ ≤ _ := m

end LottTheorems.Simplex
