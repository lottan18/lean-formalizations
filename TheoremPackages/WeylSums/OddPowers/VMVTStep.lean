import OddPowers.VMVTReduce
import OddPowers.VMVTHolder
import OddPowers.VMVTSlope

/-! The lower-degree step followed by Hölder. The two shorter estimates
are used with different orders of the pair of residue classes. -/
noncomputable section
open Finset
namespace OddPowers.VMVT


variable {p d l H b a : ℕ} {L M N C R : ℝ}

lemma Mixed.up (h : Mixed p d l H b L) (hL : L ≤ M) : Mixed p d l H b M := by
  intro Ω iΩ t w f A B μ E hw hμ he hr hb hA hB sep
  apply (h t w f A B μ E hw hμ he hr hb hA hB sep).trans
  have ha : 0 ≤ mass μ A := sum_nonneg fun i _ => hμ i
  have hc : 0 ≤ mass μ B := sum_nonneg fun i _ => hμ i
  gcongr

lemma mixed_zero (hp : p.Prime) (hd : 1 ≤ d) (hdp : d < p)
    (hb : 1 ≤ b) (hbH : b ≤ H) (h : Linear p d (H-b) L) :
    Mixed p d 0 H b L := by
  intro Ω iΩ t w f A B μ E hw hμ he hr hs _ hB _
  obtain ⟨t',hr',hs'⟩ := rescale hp hd hdp hb hbH
    (hr.mono subset_union_right) (hs.mono subset_union_right) hB
  simpa [mix,power,tri,energy] using h t' w f B μ E hw hμ he hr' hs'

theorem mixed_step (hp : p.Prime) (hdp : d < p) (hl : 1 ≤ l) (hld : l < d)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hbH : b ≤ H) (hc : l*a ≤ (d-l+1)*b)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hLM : L * M^(d-l) ≤ N^(d-l+1)) (hCN : C*N ≤ R)
    (lin : Linear p l (a-1) C) (u : Mixed p d (d-l) H a L) (v : Mixed p d (l-1) H b M) :
    Mixed p d l H b R := by
  refine Mixed.up (L:=C*N) ?_ hCN
  intro Ω iΩ t w f A B μ E hw hμ he hr hs hA hB sep
  refine restrict_mixed hp hdp hl hld ha hb hbH hc lin hN hC hw hμ he hr hA hB sep ?_
  intro T hT ht
  have hU : T ∪ B ⊆ A ∪ B := union_subset_union_left hT
  have st : Apart p t T B := fun i hi => sep i (hT hi)
  have ts : Apart p t B T := fun i hi j hj => (st j hj i hi).symm
  have hV : B ∪ T ⊆ A ∪ B := by rw [union_comm B]; exact hU
  exact interpolate hl hld hw hμ he hL hM hN hLM
    (u t w f B T μ E hw hμ he (hr.mono hV) (hs.mono hV) (hB.reduce hb) ht ts)
    (v t w f T B μ E hw hμ he (hr.mono hU) (hs.mono hU) (hA.subset hT) hB st)

end OddPowers.VMVT
end

