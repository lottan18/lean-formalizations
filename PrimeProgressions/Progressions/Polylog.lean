import Progressions.Correlation
open Real Filter Finset
noncomputable section
namespace Progressions.Divisor

theorem modulus_ready {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1) :
    ∀ᶠ X : ℕ in atTop, (modulus w X : ℝ)+2 ≤ log (size w X)^9 ∧
      modulus w X + 2 ≤ size w X := by
  filter_upwards [size_sq hw hw',modulus_bound hw hw',eventually_gt_atTop 1,
    (size_large hw hw').eventually (log_large 4),
    (size_large hw hw').eventually (log_small 9 zero_lt_one zero_lt_one)]
    with X hs hm hx hl hp
  rw [rpow_one,one_mul] at hp
  have h1 : 1 ≤ log (size w X) := by linarith
  have ht : log X ^ 4 ≤ log (size w X)^8 := by
    rw [show (8:ℕ) = 2*4 by decide,pow_mul]
    apply pow_le_pow_left₀ (log_pos (by exact_mod_cast hx : (1:ℝ)<X)).le
    exact (size_log hx hs).trans (by nlinarith)
  have hu : (modulus w X:ℝ)+2 ≤ log (size w X)^9 := by
    rw [show (9:ℕ) = 8+1 by decide,pow_succ]
    nlinarith [one_le_pow₀ h1 (n:=8)]
  exact ⟨hu,by exact_mod_cast hu.trans hp⟩

def degree (d k : ℕ) (H : Finset ℕ) :=
  let n := number d k H + 1
  1 + (1 + (1 + (2*n + (9 + 2*(2^(2*n))))))

theorem price_log (d k : ℕ) (H : Finset ℕ) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, (W:ℝ)+2 ≤ log N ^ 9 → W+2 ≤ N →
      price d k N ((W+2)*N) H K ≤ log N ^ degree d k H := by
  filter_upwards [log_large 4,log_large (K^2),log_large (2^k),
    log_large (triple d k H).card,eventually_gt_atTop 1] with N hL hK hk hc hn
  intro W hw hw'
  let L := log N
  let n := number d k H + 1
  let D := (W+2)*N
  have hl : 1 ≤ L := by unfold L; linarith
  have hp : 0 < L := zero_lt_one.trans_le hl
  have hd : 1 ≤ D := by unfold D; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlog : 1+log D ≤ L^2 :=
    calc
      _ ≤ 1+2*L := by
        apply add_le_add le_rfl
        have he := log_le_log (by positivity : (0:ℝ)<D)
          (show (D:ℝ) ≤ (N:ℝ)^2 by
            exact_mod_cast (Nat.mul_le_mul_right N hw').trans_eq (pow_two N).symm)
        simpa [L,log_pow] using he
      _ ≤ _ := by unfold L;nlinarith
  have hn' : (0:ℝ) < N := by positivity
  have hq : (D:ℝ) * (1+log D)^(2^(2*n))/N ≤ L^(9+2*(2^(2*n))) := by
    rw [pow_add,pow_mul L 2 (2^(2*n)),← div_mul_eq_mul_div]
    have hd' : (D:ℝ)/N = W+2 := by
      unfold D
      rw [Nat.cast_mul,mul_div_cancel_right₀ _ hn'.ne']
      norm_num
    rw [hd']
    have := log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ D)
    exact mul_le_mul hw (pow_le_pow_left₀ (by linarith) hlog _) (by positivity) (by positivity)
  let e := 2*n + (9+2*(2^(2*n)))
  have hi : (L*K^2)^n * ((D:ℝ) * (1+log D)^(2^(2*n))/N) ≤ L^e := by
    unfold e
    rw [pow_add L (2*n),pow_mul L 2 n]
    have := log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ D)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by rw [sq L]; exact mul_le_mul_of_nonneg_left hK.le hp.le) n)
      hq (by positivity) (by positivity)
  have hbb : (triple d k H).card *
      ((L*K^2)^n * ((D:ℝ) * (1+log D)^(2^(2*n))/N)) ≤ L^(1+e) :=
    (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans (by rw [pow_add L 1 e,pow_one]; exact mul_le_mul_of_nonneg_right hc.le (by positivity))
  have hlast : 1+L^(1+e) ≤ L^(1+(1+e)) := by
    rw [pow_add L 1 (1+e),pow_one]
    have h₁ : 4 ≤ L := hL.le
    nlinarith [one_le_pow₀ hl (n:=1+e)]
  refine le_trans (mul_le_mul_of_nonneg_left ((add_le_add le_rfl hbb).trans hlast)
    (by positivity : (0:ℝ) ≤ 2^k)) ?_
  change _ ≤ L^(1+(1+(1+e)))
  rw [pow_add L 1 (1+(1+e)),pow_one]
  exact mul_le_mul_of_nonneg_right hk.le (by positivity)

end Progressions.Divisor
