import OddPowers.VMVTBoost
import OddPowers.VMVTOne
import OddPowers.VMVTAll

/-!
# Vinogradov's mean value theorem

The proof first proves a weighted finite decoupling inequality by induction
on the degree, and then counts integer tuples by finite orthogonality.
All positive degrees and all moment orders use the same argument.
-/
noncomputable section
open Finset
namespace OddPowers.VMVT


theorem critical_decoupling {d p : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (hdp : d < p) :
    Critical p d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases he : d = 1
    · subst d
      exact critical_one hp
    exact close_iteration hp (by omega) hdp (fun i hi hid => ih i hid hi (hid.trans hdp))

theorem critical {d s : ℕ} (hd : 2 ≤ d) (hs : 2*s = d*(d+1)) : MeanValue d s :=
  meanValue_of_critical d s hd hs (fun _ hp hdp => critical_decoupling hp (by omega) hdp)

/-- One constant works simultaneously for all moments. -/
theorem vinogradov_mean_value (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ∀ s : ℕ,
      (VMVT.count d s X : ℝ) ≤ C * (X:ℝ)^ε *
        ((X:ℝ)^s + (X:ℝ)^((2:ℝ)*s-(tri d:ℝ))) :=
  all_moments d hd (fun _ hp hdp => critical_decoupling hp hd hdp) ε hε

end OddPowers.VMVT
end

