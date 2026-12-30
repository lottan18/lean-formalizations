import Progressions.Reduction
open Filter Finset Polynomial
noncomputable section
namespace Progressions.Twins

def DenseInput : Prop :=
  ∀ k : ℕ, ∀ Q : Family 1 k, Vanishes Q → Function.Injective Q → Recurrence Q

def SieveInput : Prop :=
  ∀ H : Finset ℕ, Admissible H → ∀ ε : ℝ, 0 < ε →
  ∀ k : ℕ, ∀ Q : Family 1 k, Vanishes Q → Function.Injective Q → TransferInput Q H 1 ε

theorem theorem_1_of_inputs (hr : DenseInput) (ht : SieveInput) : twinTheorem := by
  classical
  intro H m ε ha he hc k P hp δ hd
  let Q : Family 1 k := fun j _ => P j
  have hv : Vanishes Q := fun j _ => hp j
  have hg : generalPosition Q := fun _ _ _ _ _ => rfl
  have hs : Sparse Q H ε :=
    sparse_dedup hv hg (fun l F hf _ hi => sparse_of_inputs
      zero_lt_one le_rfl he hf (hr l F hf hi) (ht H ha ε he l F hf hi))
  obtain ⟨c,hc,hcount⟩ := hc
  obtain ⟨L,_,hs⟩ := hs
  filter_upwards [hs (δ*c) (by positivity),hcount] with X h h'
  intro A hA hcard
  have hb : inside (A.image embedOne) X := by
    intro z hz i
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact (mem_Icc.mp (mem_filter.mp (hA hw)).1).2
  have heq : (A.image embedOne).card = A.card := card_image_of_injective _ embedOne_inj
  have hl : δ*c * volume 1 (exponent 1 H) X ≤ (A.image embedOne).card := by
    rw [heq,exponent,mul_one,volume,pow_one,mul_assoc,← mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left h' hd.le).trans hcard
  obtain ⟨x,y,⟨hx,hy,hxy⟩,_⟩ := h _ hb (twin_support hA) hl
  refine ⟨x 0,y,hx 0,hy,fun j => ?_⟩
  obtain ⟨z,hz,hz'⟩ := hxy j
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
  exact ⟨n,hn,hz' 0⟩

theorem fixed_primes_of_inputs (hr : DenseInput) (ht : SieveInput)
    {H : Finset ℕ} {m : ℕ} {ε : ℝ} (ha : Admissible H) (he : 0 < ε) (hc : Count H m ε) :
    ∃ S ⊆ H, S.card = m+1 ∧ ShiftConclusion S :=
  corollary_1_1 hc (theorem_1_of_inputs hr ht H m ε ha he hc)

theorem gap_of_inputs (hr : DenseInput) (ht : SieveInput) (hp : PolymathInput) :
    GapConclusion := corollary_1_2 hp (theorem_1_of_inputs hr ht)

end Progressions.Twins
