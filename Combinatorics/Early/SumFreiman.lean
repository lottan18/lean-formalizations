import Early.SumFreimanEndpoints
import Early.SumFreimanNormalize
import Early.SumFreimanGain

/-! Freiman's theorem on small sumsets in the integers, restricted
to the positive integer sets used in §2.1. -/
open Finset Cslib.Combinatorics.Additive
open scoped Pointwise
namespace Early.SumProduct.Freiman
variable {M : ℕ} {A : Finset ℕ}

theorem covers [NeZero M] {S : Finset (ZMod M)} (he : A.image (red M) = S)
    (hz : 0 ∈ A) (hg : A.gcd id = 1)
    (h : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S + sumsetStabilizer (S+S)) :
    S+S = univ := by
  have h0 : (0 : ZMod M) ∈ S := he ▸ mem_image.mpr ⟨0,hz,map_zero _⟩
  have hp : (0 : ZMod M) ∈ S+S := mem_add.mpr ⟨_,h0,_,h0,add_zero _⟩
  have ht : (S+S).Nonempty := ⟨0,hp⟩
  let K := AddAction.stabilizer (ZMod M) (S+S)
  have hm (g : ZMod M) : g ∈ K ↔ ∀ a ∈ S+S, g+a ∈ S+S :=
    (mem_sumsetStabilizer_iff_mem_addActionStabilizer ht).symm.trans
      (mem_sumsetStabilizer_iff ht)
  have ha (a : ℕ) (ha : a ∈ A) : (a:ZMod M) ∈ K := by
    have hx : (a:ZMod M) ∈ S := he ▸ mem_image_of_mem (red M) ha
    apply (hm _).mpr
    intro u hu
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_add.mp hu
    obtain ⟨w,hw,g,hg,heq⟩ := mem_add.mp (h a hx b hb)
    have hwc : w+c ∈ S+S := mem_add.mpr ⟨w,hw,c,hc,rfl⟩
    have hh := (mem_sumsetStabilizer_iff ht).mp hg (w+c) hwc
    rw [← add_assoc,← heq,add_comm w g,add_assoc]
    exact hh
  have h1 : (1:ZMod M) ∈ K := by simpa [hg] using gcd_mem ha
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ K := by simpa using K.nsmul_mem h1 x.val
  simpa using (hm _).mp hx 0 hp

theorem normalized_bound (hm : 0 < M) (hz : 0 ∈ A) (hu : M ∈ A)
    (hb : ∀ a ∈ A, a ≤ M) (hg : A.gcd id = 1)
    (hk : 3 ≤ A.card) (h : (A+A).card ≤ 3*A.card-4) :
    M + A.card ≤ (A+A).card := by
  letI : NeZero M := ⟨hm.ne'⟩
  let S := A.image (red M)
  have he : A.image (red M) = S := rfl
  have hc : S.card + 1 = A.card := image_card hm hz hu hb
  obtain ⟨D,hd,hc',hf⟩ := endpoints hz hu hb
  have hfull : S+S = univ := by
    apply covers he hz hg
    intro x hx y hy
    by_contra hxy
    have hl := gain he hd hf hx hy hxy
    omega
  have hv := lift_card hd hf
  rw [image_sum,he,hfull,card_univ,ZMod.card] at hv
  omega

theorem progression (hp : ∀ a ∈ A, 0 < a)
    (hk : 3 ≤ A.card) (h : (A+A).card ≤ 3*A.card-4) :
    ∃ (x d M : ℕ) (B : Finset ℕ), 0 < x ∧ 0 < d ∧ 0 ∈ B ∧ (∀ b ∈ B, b ≤ M) ∧
      B.card = A.card ∧ A = B.image (fun b => x + b*d) ∧ M + A.card ≤ (A+A).card := by
  obtain ⟨x,d,M,B,hx,hd,hm,hz,hu,hb,hg,hc,hs,he⟩ := normalize hp (by omega)
  exact ⟨x,d,M,B,hx,hd,hz,hb,hc,he,by
    rw [← hc,← hs]
    exact normalized_bound hm hz hu hb hg (by omega) (by omega)⟩

end Early.SumProduct.Freiman
