import TwoSquares.SliceDecay
import TwoSquares.Sampling

/-! Passing between the lattice in one residue class and the compact spatial grid. -/
noncomputable section
namespace TwoSquares.Paper
open Real MeasureTheory Finset Profile
open scoped ContDiff

def cell (H : ℝ) (q s : ℕ) : Finset ℕ := (grid H).filter fun x => x % q = s

theorem grid_sum {H : ℝ} (hH : 0 < H) {q s : ℕ} (hs : s < q)
    (f : ℝ → ℂ) (hx : ∀ t, f t ≠ 0 → t ∈ Set.Icc 1 2) :
    (∑' k : ℤ, f ((q/H)*((s:ℝ)/q+k))) =
    ∑ v ∈ cell H q s, f (v/H) := by
  have hq : 0 < q := by omega
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  let i (v : ℕ) : ℤ := (v/q : ℕ)
  have hrepr (v : ℕ) (hv : v ∈ cell H q s) : s + q*(v/q) = v :=
    (congrArg (· + q*(v/q)) (mem_filter.mp hv).2.symm).trans (Nat.mod_add_div v q)
  have hi : Set.InjOn i (cell H q s) := by
    intro v hv w hw he
    have hh : v/q = w/q := by unfold i at he; exact_mod_cast he
    rw [← hrepr v hv, hh, hrepr w hw]
  rw [tsum_eq_sum (s:=(cell H q s).image i) ?_, sum_image hi]
  · exact sum_congr rfl fun v hv => by
      have hm : (s:ℝ) + q * (i v:ℝ) = v := by dsimp [i]; exact_mod_cast hrepr v hv
      congr 1
      field_simp
      linarith
  · intro k hk
    by_contra hne
    obtain ⟨hlo,hhi⟩ := hx _ hne
    rw [show (q/H)*((s:ℝ)/q+k) = (s + (q:ℝ)*k)/H by field_simp] at hlo hhi
    have hp := (le_div_iff₀ hH).mp hlo
    have hpos : 0 < (s:ℤ) + (q:ℤ)*k := by
      exact_mod_cast (show 0 < (s:ℝ) + (q:ℝ)*k by linarith)
    have hk0 : 0 ≤ k := by
      by_contra! hn
      have h := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show (0:ℤ) ≤ q by omega)
      omega
    let v := s + q*k.toNat
    have hmod : v%q = s := by simp [v,Nat.mod_eq_of_lt hs]
    have hdiv : v/q = k.toNat := by
      simp [v, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hs]
    have hcast : (v:ℝ) = (s:ℝ)+q*k := by
      exact_mod_cast (show (v:ℤ) = (s:ℤ)+q*k by simp [v,Int.toNat_of_nonneg hk0])
    have h1 : 1 ≤ v := by
      exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast (show (v:ℝ) ≠ 0 by linarith))
    have h2 : v ≤ ⌊2*H⌋₊ := Nat.le_floor (by rw [hcast]; exact (div_le_iff₀ hH).mp hhi)
    exact hk (mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,hmod⟩,
      by unfold i; rw [hdiv, Int.toNat_of_nonneg hk0]⟩)

end TwoSquares.Paper
