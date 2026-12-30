import GroupIntersective.Main
import GroupIntersective.SparseEntry

/-! Recombination of the two branches of Proposition 5.1. The outstanding
sparsification estimate has only the weighted Fourier alternative (12.2)
as its input, with the restrictions in (12.1). -/
noncomputable section
open Real Polynomial Filter Finset GroupIntersective.Sieve
namespace GroupIntersective

def SparseFourier {h : ℤ[X]} (hi : IsIntersective h) (ε : ℝ) : Prop :=
  ∀ C b : ℝ, 1 ≤ C → 0 < b →
    ∃ c D d : ℝ, 0 < c ∧ c < 1/10 ∧ 2+|log b| ≤ D ∧ 0 < d ∧ d ≤ b ∧
      ∀ᶠ X : ℝ in atTop, ∀ (ℓ : ℕ) (A : Finset ℤ), 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
        A ⊆ box X → Avoids (auxiliary hi ℓ) ↑A →
        exp (-c*F ε X) < density A X → density A X ≤ c →
        FourierInput A X ε C b → SparseGain hi ε D d X A

theorem proposition_5_1_of_sparse {h : ℤ[X]} (hi : IsIntersective h)
    (hp : Lemma_5_4) (hm : Lemma_10_1 hi) {ε : ℝ} (he : 0 < ε)
    (hsparse : SparseFourier hi ε) : Proposition_5_1 hi ε := by
  obtain ⟨C,b,hC,hb,hfm⟩ := equation_12_2 hi hm he
  obtain ⟨c,D,d,hc,hc',hD,hd,hd',hs⟩ := hsparse C b hC hb
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 (hfm.and hs)
  obtain ⟨R,⟨hR,hR'⟩,hl⟩ := (((eventually_gt_atTop (10:ℝ)).and
    (eventually_ge_atTop X₀)).and (classical_case hi hp hm he hc)).exists
  let K : Constants := ⟨c,R,D,d,hc,hc',hR,by linarith [abs_nonneg (log b)],hd⟩
  refine ⟨K,?_⟩
  intro X ℓ A hX hℓ hle hA hfree α ha hu
  by_cases h : c < α
  · obtain ⟨q,n,x,hq,hn,hP,hs,hg⟩ := hl X ℓ A hX hℓ hle hA hfree h hu
    exact Or.inr ⟨q,n,x,hq,hn,hP,Or.inl ⟨h,hs,hg⟩⟩
  have hu' : α ≤ c := le_of_not_gt h
  rcases le_or_gt α (exp (-c*F ε X)) with hstop|hgo
  · exact Or.inl ⟨hu',hstop⟩
  obtain ⟨hdisj,hs'⟩ := hX₀ X (hR'.trans hX)
  have hx : 0 < X := lt_of_lt_of_le (by linarith : 0 < R) hX
  have hg : SparseGain hi ε D d X A := by
    rcases hdisj ℓ A c hℓ hle hA hfree hc' hgo hu' with hf|hint
    · exact hs' ℓ A hℓ hle hA hfree hgo hu' hf
    · exact sparse_interval hi he hx hb hD hd' ha (hu'.trans hc'.le) hint
  obtain ⟨q,n,x,hq,hn,hP,hinc⟩ := hg
  exact Or.inr ⟨q,n,x,hq,hn,hP,Or.inr ⟨hu',hinc⟩⟩

theorem theorem_1_1_of_sparse (hp : Lemma_5_4) (hA : FundamentalLemma)
    (hw : Lemma_8_1)
    (hB : ∀ (h : ℤ[X]) (hi : IsIntersective h), 2 ≤ h.natDegree → PositiveShape h →
      Theorem_B_ii hi)
    (hmajor : ∀ (h : ℤ[X]) (hi : IsIntersective h), 2 ≤ h.natDegree → PositiveShape h →
      ∀ w : ℝ → ℝ, SmoothWeight w → Lemma_9_1 hi w)
    (hsparse : ∀ (h : ℤ[X]) (hi : IsIntersective h), 2 ≤ h.natDegree → PositiveShape h →
      ∀ ε : ℝ, 0 < ε → SparseFourier hi ε) : Theorem_1_1 := by
  apply theorem_1_1_of_proposition_5_1
  intro h hi hk hs ε he
  obtain ⟨w,hw⟩ := hw
  exact proposition_5_1_of_sparse hi hp
    (lemma_10_1 hi hk hs hw hp hA (hB h hi hk hs) (hmajor h hi hk hs w hw))
    he (hsparse h hi hk hs ε he)

end GroupIntersective
