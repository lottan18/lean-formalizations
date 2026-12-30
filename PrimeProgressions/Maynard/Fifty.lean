import Maynard.Count
import Maynard.Margin
import Progressions.TwinProof

open Filter Finset
noncomputable section
namespace Progressions.Twins

theorem count50 (hv : BombieriVinogradov) (ht : PrimeGaps.ExistsEpsCert 50)
    {H : Finset ℕ} (ha : Admissible H) (hc : H.card = 50) :
    ∃ ε : ℝ, 0 < ε ∧ Count H 1 ε := by
  have hadm := sorted_admissible ha hc
  obtain ⟨a,c,F,ha,ha',hc',hF,hs,hm⟩ := margin50 hv ht _ hadm
  have h := count_of_margin (m:=1) (by decide) hadm ha ha' hc' hF hs
  rw [H.image_orderEmbOfFin_univ hc] at h
  apply h
  filter_upwards [hm] with N hn
  intro v hv
  rw [Nat.cast_one]
  exact hn v hv

end Progressions.Twins
