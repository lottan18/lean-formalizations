import OddPowers.ModernNumerical
import OddPowers.VMVT
import OddPowers.Mixed

/-! # The modern Weyl exponent

The exponent following Theorem 1.1 of arXiv:2609.16595v1 comes
from the degree k−1 critical mean value. The proof of the deduction
is in ModernShift through ModernAdmissible. The analytic estimate
has the q/P^k term of (2.22), as in the classical specialization. -/

noncomputable section
open Finset
namespace OddPowers

variable {k s : ℕ}

theorem critical_mean (hd : 2 ≤ k) :
    VMVT.MeanValue k (VMVT.tri k) :=
  VMVT.critical hd (VMVT.twice_tri _)

/-- The modern choice of σ in (2.22). -/
theorem modern_admissible (hk : 3 ≤ k) : Admissible k (1/((k:ℝ)*(k-1:ℝ))) :=
  Modern.admissible hk (critical_mean (by omega))

theorem theorem_1_1_modern (hk : 1 < k) (ho : Odd k) (hs : 0 < s) (he : Even s)
    (hsk : s ≤ k) : Upper k s (s*(1/((k:ℝ)*(k-1:ℝ)))) :=
  theorem_1_1 hk ho hs he hsk (modern_admissible (odd_degree hk ho))

/-- The displayed exponent for odd k > 5 and even s ∈ [k−1]. -/
theorem above_quintic (hk : 5 < k) (ho : Odd k) (hs : 0 < s) (he : Even s)
    (hsk : s ≤ k-1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ A ⊆ Icc 1 N, Avoids k s A →
      (A.card:ℝ) ≤ C * (N:ℝ)^(1-(s:ℝ)/((k:ℝ)^2*(k-1:ℝ))+ε) :=
  Modern.specialize hk ho hs he hsk (critical_mean (by omega)) ε hε

theorem theorem_1_2_modern {e : Fin s → ℕ} (ho : ∀ i, Odd (e i)) (hk : ∃ i, e i ≠ 1)
    (hs : 0 < s) (he : Even s) (hsk : s ≤ common e) :
    UpperMixed e (1/((common e:ℝ)*(common e-1:ℝ))) :=
  theorem_1_2 ho hk hs he hsk
    (modern_admissible (odd_degree (common_gt_one ho hk) (common_odd ho)))

end OddPowers
end
