import Progressions.LargeNorm
import Progressions.PrimeLatticePaper
open Real Filter Finset PrimeLattice.CoherentDensification
noncomputable section
namespace Progressions.Diagnostic
open Progressions.Dual Progressions.Lattice

def TooLarge (s k M N W : ℕ) [NeZero M] [NeZero N] (χ : ℝ → ℝ) (η : ℝ)
    (b : Vec 1) : Prop :=
  ∀ (A : Type) (q : A → Fin s → Box 1 N) (a : Fin k → A),
    1 < cubeNorm (joint M q a) (fun z => majorant {0} χ W η b z - 1)

/-- At any fixed scale exponent L and fixed positive s, the last norm
bound following (4.10) fails for sufficiently many blocks. This uses the
actual W, majorant and prime density. Even k is fixed before X grows. -/
theorem fixed_scale_obstruction {L s : ℕ} (hL : 0 < L) (hs : 0 < s)
    {η : ℝ} (he : 0 < η) (heu : η < (1/2)/2) {χ : ℝ → ℝ} (hχ : Cutoff χ) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ X : ℕ in atTop,
    let W := modulus (1/10) X
    let N := size (1/10) X
    let M := stepLimit L N
    1 < N ∧ 0 < M ∧ ∀ [NeZero N] [NeZero M],
      ∃ b ∈ residues 1 {0} W, TooLarge s k M N W χ η b := by
  classical
  let a : ℝ := 1/10
  have ha : 0 < a := by norm_num [a]
  have ha' : a ≤ 1 := by norm_num [a]
  let δ := (log 2/2)^1
  have hd : 0 < δ := by
    have hl := log_pos (by norm_num : (1:ℝ)<2)
    unfold δ
    positivity
  let ρ := target 1 {0} η δ
  have hρ : 0 < ρ := target_pos hd he 1 {0}
  obtain ⟨k,hk,ho⟩ := order_exists L s hs
  refine ⟨k,hk,?_⟩
  filter_upwards [eventually_gt_atTop 1,(size_large ha ha').eventually (eventually_gt_atTop 1),
    size_sq ha ha',modulus_bound ha ha',log_margin ha ha' (by norm_num : (0:ℝ)<1/2) 4,
    edge_small ha ha' hd 1 (exponent 1 {0}),prime_density 1,
    (limits_grow ha ha' hL).eventually (eventually_gt_atTop 0),
    log_large 1,log_large (2^Fintype.card (Fin k → V s)/ρ),height ha ha' he]
    with X hX hN hsq hw hw' hedge hdens hM hl hbig hheight
  refine ⟨hN,hM,?_⟩
  intro instN instM
  have hW : 0 < modulus a X := primorial_pos _
  have hi : inside (primeBox 1 X) X := fun z hz => ((mem_primeBox z).mp hz).2
  have hsup := prime_support (A:=primeBox 1 X) (X:=X) (Subset.refl _)
  obtain ⟨b,hb,hf⟩ := w_trick (N:=size a X) hd he (by norm_num : (0:ℝ)<1/2)
    hX hW rfl hN (Nat.succ_pos _) (hw.trans hw'.le) (size_log hX hsq)
    (fun _ h => Nat.prime_of_mem_primesLE h) (primorial_eq_prod_primesLE (level a X))
    hsup hi (by simpa [exponent,δ] using hdens) hedge
  refine ⟨b,hb,?_⟩
  intro A q u
  have hdom := dominated (N:=size a X) hχ hW hN (Nat.lt_succ_sqrt' (size a X)).le
    he (by norm_num : (0:ℝ)<1/2) heu hsup b
  have hlog : 0 < log (size a X) := log_pos (by exact_mod_cast hN)
  have hl' : log (size a X) ≤ log X :=
    log_le_log (by positivity) (Nat.cast_le.mpr (Nat.div_le_self _ _))
  have hm : (stepLimit L (size a X):ℝ) ≤ log X ^ L :=
    (Nat.floor_le (pow_nonneg hlog.le L)).trans (pow_le_pow_left₀ hlog.le hl' L)
  exact large_weight_norm (amplitude_pos hW hN he _) (majorant_nonneg hW hN he b) hdom hf
    q u hρ hl hbig (by simpa using hheight) ho hm

end Progressions.Diagnostic
