import Progressions.TwinSieve
import Progressions.TwinTuple

/-! Polynomial progressions in the generalized twin primes, Lott–Ponagandla.
The first result uses only the size and support of the set. The passage
to relative density uses the ambient count from Theorem B. -/
open Finset Filter Polynomial
noncomputable section
namespace Progressions.Twins
open Selberg Reference

theorem box_estimates : BoxEstimates := by
  intro T ha ε he k P hz hi
  have hg : generalPosition P := by
    intro a b _ i i'
    rw [Subsingleton.elim i i']
  obtain ⟨A,hA⟩ := bounded
  have h : Rect.Estimate 1 T 1 χ := tuple_forms T zero_lt_one le_rfl
  exact Repair.boxes zero_lt_one le_rfl (BoundedSplit.combine Nat.one_pos hg
    zero_lt_one le_rfl he cutoff (h.pet zero_lt_one le_rfl hA Nat.one_pos hz hg hi)
    (h.boxes zero_lt_one le_rfl))

/-- The absolute-density version, with the narrow step retained. No lower
bound for the number of translates containing primes is used here. -/
theorem rough_progressions {H : Finset ℕ} (ha : Admissible H) {ε : ℝ} (he : 0 < ε)
    {k : ℕ} {P : Fin k → Polynomial ℤ} (hp : ∀ j, (P j).eval 0 = 0) :
    ∃ L : ℕ, 0 < L ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      ∀ A : Finset ℕ, A ⊆ Icc 1 N →
      (∀ n ∈ A, Rough (∏ h ∈ H, (n+h)) ((n:ℝ)^ε)) →
      δ * N / Real.log N ^ H.card ≤ (A.card:ℝ) →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (y:ℝ) < Real.log N ^ L ∧
        ∀ j, ∃ z ∈ A, (z:ℤ) = (x:ℤ) + (P j).eval (y:ℤ) := by
  classical
  let Q : Family 1 k := fun j _ => P j
  have hv : Vanishes Q := fun j _ => hp j
  have hg : generalPosition Q := fun _ _ _ _ _ => rfl
  have hs : Sparse Q H ε :=
    sparse_dedup hv hg (fun l F hf _ hi => sparse_of_inputs
      zero_lt_one le_rfl he hf (theorem_E hf)
        (transfer_of_boxes zero_lt_one le_rfl (box_estimates H ha ε he l F hf hi)))
  obtain ⟨L,hL,hs⟩ := hs
  refine ⟨L,hL,fun δ hd => ?_⟩
  filter_upwards [hs δ hd] with N h
  intro A hA hr hcard
  have hb : inside (A.image embedOne) N := by
    intro z hz i
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact (mem_Icc.mp (hA hw)).2
  have hu : OnSupport (A.image embedOne) H ε := by
    intro z hz i
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact ⟨(mem_Icc.mp (hA hw)).1,hr w hw⟩
  have hl : δ * volume 1 (exponent 1 H) N ≤ (A.image embedOne).card := by
    rw [card_image_of_injective _ embedOne_inj,exponent,mul_one,volume,pow_one,← mul_div_assoc]
    exact hcard
  obtain ⟨x,y,⟨hx,hy,hxy⟩,hm⟩ := h _ hb hu hl
  refine ⟨x 0,y,hx 0,hy,hm,fun j => ?_⟩
  obtain ⟨z,hz,hz'⟩ := hxy j
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
  exact ⟨n,hn,hz' 0⟩

/-- Theorem 1 for the ambient sets supplied by Theorem B. -/
theorem polynomial_progressions : twinTheorem :=
  theorem_1 PSZ.polynomial_grid box_estimates

theorem fixed_primes {H : Finset ℕ} {m : ℕ} {ε : ℝ} (ha : Admissible H)
    (he : 0 < ε) (hc : Count H m ε) :
    ∃ S ⊆ H, S.card = m+1 ∧ ShiftConclusion S :=
  corollary_1_1 hc (polynomial_progressions _ _ _ ha he hc)

theorem gap_from_count {ε : ℝ} (he : 0 < ε) (hc : Count engelsma50 1 ε) :
    GapConclusion := gap_of_engelsma50 polynomial_progressions he hc

end Progressions.Twins
