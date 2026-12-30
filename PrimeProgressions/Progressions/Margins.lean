import Progressions.Polylog
import Progressions.TerminalBound
import Progressions.VanDerCorput
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification Real Filter
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Divisor
variable {w K u : ℝ} {χ : ℝ → ℝ}

set_option maxHeartbeats 900000 in
/-- A uniform estimate for the summand at every integer step,
including all collided shifts. This is for the short boundary strips,
where a polylogarithmic upper bound suffices. -/
theorem arbitrary_shifts (d k : ℕ) (H : Finset ℕ)
    (hw : 0 < w) (hw' : w ≤ 1) (hu : 0 < u) (hu' : u ≤ 1)
    (hχ : ∀ t, |χ t| ≤ K) :
    ∀ᶠ X : ℕ in atTop, ∀ [NeZero (size w X)], ∀ b ∈ residues d H (modulus w X),
    ∀ {A : Type} [Fintype A] [Nonempty A],
    ∀ (p : A → Fin k → Box d (size w X)) (G : A → Box d (size w X) → ℝ),
    (∀ a x, |G a x| ≤ ∏ i, (majorant H χ (modulus w X) u b (x+p a i) + 1)) →
    |average (fun a => average (G a))| ≤ log (size w X) ^ degree d k H := by
  have hm := size_large hw hw'
  filter_upwards [modulus_ready hw hw',hm.eventually (eventually_gt_atTop 1),
    hm.eventually (eventually_ge_atTop (H.sup id)),hm.eventually (price_log d k H K)]
    with X hW hn hh hc
  intro inst b hb A hA hA' p G hG
  let W := modulus w X
  let N := size w X
  have hp : 0 < W := primorial_pos _
  have hd (i : Fin d) (h : ℕ) (h' : h ∈ H) : W*N+(b i+h) ≤ (W+2)*N := by
    have ht : h ≤ N := (show h ≤ H.sup id from le_sup (f:=id) h').trans hh
    have hu : b i < W := (allowed_mem.mp (Fintype.mem_piFinset.mp hb i)).1
    have hv : W+2 ≤ N := hW.2
    rw [add_mul]
    omega
  have hs (a : A) : |average (G a)| ≤ log N ^ degree d k H := by
    apply (abs_average_le_average_abs _).trans
    have hmain := correlation (k:=k) (N:=N) (D:=(W+2)*N) (d:=d)
      hp hn hu hu' hχ H b hd (p a)
    apply le_trans _ (hc W hW.1 hW.2)
    apply le_trans _ hmain
    exact average_mono (hG a)
  exact (abs_average_le_average_abs _).trans ((average_mono hs).trans_eq (average_const _))

/-- Decay at the two powers of log used for terminal and count lengths. -/
theorem shrink {b m e : ℕ} (hb : b+e < m) (s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 2*(s * stepLimit b N:ℕ) * log N ^ e / stepLimit m N ≤ δ := by
  filter_upwards [log_large 2,log_large (4*s/δ)] with N hl hs
  have h1 : 1 ≤ log N := by linarith
  have hp : 0 < log N := by linarith
  have hu : 2 ≤ log N ^ m := hl.le.trans
    ((pow_one (log N)).symm.le.trans (pow_le_pow_right₀ h1 (by omega : 1 ≤ m)))
  have hf : log N ^ m ≤ 2 * stepLimit m N := by
    unfold stepLimit
    linarith [Nat.lt_floor_add_one (log N ^ m)]
  have hm : 0 < (stepLimit m N:ℝ) := by linarith
  have ht : (stepLimit b N:ℝ) ≤ log N ^ b := Nat.floor_le (by positivity)
  rw [div_le_iff₀ hm,Nat.cast_mul]
  calc
    _ ≤ 2*((s:ℝ)*log N^b)*log N^e := by gcongr
    _ = 2*(s:ℝ)*log N^(b+e) := by rw [pow_add];ring
    _ ≤ δ/2 * log N^(b+e+1) := by
      rw [pow_succ,mul_left_comm (δ/2),mul_comm (2*(s:ℝ))]
      exact mul_le_mul_of_nonneg_left (by linarith [(div_lt_iff₀ hδ).mp hs]) (by positivity)
    _ ≤ δ/2 * (2 * stepLimit m N) := by
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h1 hb).trans hf) (by positivity)
    _ = _ := by ring

end Progressions.Divisor
