import OddPowers.ModernAdmissible
import OddPowers.VMVTCount
import OddPowers.Main

/-! Converting the degree d=k−1 mean value to the specialization
following Theorem 1.1 of arXiv:2609.16595v1. -/

noncomputable section
open Finset Real CircleMethod
namespace OddPowers.Modern
open VMVT
variable {P q d k s : ℕ} {a : ℤ} {α : ℝ}

theorem admissible (hk : 3 ≤ k) (h : MeanValue (k-1) (tri (k-1))) :
    Admissible k (1/((k:ℝ)*(k-1:ℝ))) := by
  have ha := from_mean (d:=k-1) (by omega) (twice_tri (k-1)) h
  rwa [Nat.sub_add_cancel (show 1 ≤ k by omega),
    Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one] at ha

theorem saving (hk : 5 < k) (hsk : s ≤ k) :
    save k (s*(1/((k:ℝ)*(k-1:ℝ)))) = s/((k:ℝ)^2*(k-1:ℝ)) := by
  have hk₁ : (5:ℝ) < k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hd : 0 < (k:ℝ)-1 := by linarith
  have hs : (s:ℝ) ≤ k := by exact_mod_cast hsk
  have hle : (s:ℝ)*(1/((k:ℝ)*(k-1:ℝ))) ≤ 1/2 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
    nlinarith
  rw [save,min_eq_left hle]
  field_simp

theorem specialize (hk : 5 < k) (ho : Odd k) (hs : 0 < s) (he : Even s)
    (hsk : s ≤ k-1) (hm : MeanValue (k-1) (tri (k-1))) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ A ⊆ Icc 1 N, Avoids k s A →
      (A.card:ℝ) ≤ C * (N:ℝ)^(1-(s:ℝ)/((k:ℝ)^2*(k-1:ℝ))+ε) := by
  have h := theorem_1_1 (by omega) ho hs he (by omega) (admissible (by omega) hm) ε hε
  rwa [saving hk (by omega : s ≤ k)] at h

end OddPowers.Modern
end
