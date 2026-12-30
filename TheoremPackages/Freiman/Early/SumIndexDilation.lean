import Early.SumIndexSlice
import Early.SumIndexStep

/-! The auxiliary coordinate for a normalized integer set of large
diameter. The two endpoints have the same coordinate. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct.Index
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {U S X Y : Finset G}
open Freiman
variable {M : ℕ} [NeZero M] {A : Finset ℕ} {B H : Finset (ZMod M)}

theorem quotient_tiling (hz : 0 ∈ A) (hu : M ∈ A) (hb : ∀ a ∈ A, a ≤ M)
    (hk : 7 ≤ A.card) (hd : 2*A.card ≤ M+1) (hs : (A+A).card ≤ 3*A.card-3)
    (he : A.image (red M) = B) (hG : Spans B univ) (hc : Critical B H)
    {f : ZMod M →+ G} (hf : ∀ g, f g = 0 ↔ g ∈ H) : Coordinate B := by
  have hm : 0 < M := by omega
  have hcard : B.card + 1 = A.card := he ▸ image_card hm hz hu hb
  have h0 : 0 ∈ B := he ▸ mem_image.mpr ⟨0,hz,map_zero _⟩
  have hspace : 2*B.card + 1 ≤ (univ : Finset (ZMod M)).card := by
    rw [card_univ,ZMod.card]; omega
  obtain ⟨hq,hq'⟩ := hc.quotient hf h0 hG hspace
  let g := f.comp (red M)
  have hr : B.image f = A.image g := by rw [← he,image_image]; rfl
  rw [hr] at hq hq'
  apply Coordinate.pull f
  rw [hr]
  have hg : g M = 0 := by
    change f (red M M) = 0
    rw [show red M M = 0 from ZMod.natCast_self M,map_zero]
  have h0' : 0 ∈ A.image g := mem_image.mpr ⟨0,hz,map_zero _⟩
  apply Tiling.coordinate (h:=H.card) (a:=fun x => (slice g A x).card)
    (t:=fun x => (slice g (A+A) x).card) _ hq
  refine ⟨hc.lower,h0',?_,hq',?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [slice_sum]
  · rw [slice_sum,← hr,← quotient_card hf]
    have := hc.holes
    omega
  · rw [slice_sum,← image_add g,slice_sum]
    omega
  · exact fun _ hx => card_pos.mpr (slice_nonempty hx)
  · have hs' : M ∈ slice g A 0 := mem_filter.mpr ⟨hu,hg⟩
    have hm' : ((slice g A 0).erase M).card ≤ H.card := slice_max hb hf h0'
    rw [← card_erase_add_one hs']
    omega
  · intro x hx hx'
    have hn : M ∉ slice g A x := fun h => hx' ((mem_filter.mp h).2.symm.trans hg)
    have hm' : ((slice g A x).erase M).card ≤ H.card := slice_max hb hf hx
    rwa [erase_eq_of_notMem hn] at hm'
  · exact fun _ hx _ hy => slice_bound hx hy
  exact fun x _ h => slice_twice hz hu hb hg x h

theorem spans_reduction (hg : A.gcd id = 1) : Spans (A.image (red M)) univ := by
  intro Y hy hs y _
  have h : ∀ a ∈ A, (a:ZMod M) ∈ hy.group :=
    fun _ ha => hs (mem_image_of_mem (red M) ha)
  have h1 : (1:ZMod M) ∈ hy.group := by simpa [hg] using gcd_mem h
  have hy' : y ∈ hy.group := by simpa using hy.group.nsmul_mem h1 y.val
  exact hy'

theorem dilation (hz : 0 ∈ A) (hu : M ∈ A) (hb : ∀ a ∈ A, a ≤ M)
    (hg : A.gcd id = 1) (hk : 7 ≤ A.card) (hd : 2*A.card ≤ M+1)
    (hs : (A+A).card ≤ 3*A.card-3) : Coordinate (A.image (red M)) := by
  let B := A.image (red M)
  have h0 : 0 ∈ B := mem_image.mpr ⟨0,hz,map_zero _⟩
  have hc : B.card + 1 = A.card := image_card (by omega) hz hu hb
  have hspace : 2*B.card + 1 ≤ (univ : Finset (ZMod M)).card := by
    rw [card_univ,ZMod.card]; omega
  have hsum : (B+B).card + 1 ≤ 2*B.card := by
    obtain ⟨D,hd',hc',hf⟩ := endpoints hz hu hb
    have hv := lift_card hd' hf
    rw [image_sum] at hv
    unfold B at *
    omega
  rcases critical (by omega) h0 hsum hspace with h|⟨H,hH⟩
  · exact h.coordinate h0 (by omega) (by omega)
  classical
  let f := QuotientAddGroup.mk' hH.toGroupSet.group
  exact quotient_tiling hz hu hb hk hd hs rfl (spans_reduction hg) hH
    (f:=f) (fun x => QuotientAddGroup.eq_zero_iff x)

end Early.SumProduct.Index
end
