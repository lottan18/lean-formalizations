import Early.CoverOrbit

/-! Numerical checks surrounding Table 1.

The density test must use exact arithmetic, including on the lists
arising after partitioning. For instance [2,3,6] has sum exactly 1,
whereas adding the three binary64 reciprocals in order yields a
number below 1. Replaying this test on the supports distinguishes
the five absent supports of period 108 and the 132 of period 216.

A second issue arises if one first keeps a single translate and
then compares the retained representatives by multiplication alone.
The following pair is identified by multiplication by 7 followed
by translation by 40. Neither operation alone identifies the pair.
The exhaustive computations use the full affine action. -/
open Finset
namespace Early.Cover

theorem boundary_density :
    (1:ℚ)/2 + 1/3 + 1/6 = 1 ∧
    (1:ℚ)/9 + 1/27 + 1/2 + 1/3 + 1/54 = 1 := by norm_num

def pairA : System :=
  {(1,2),(2,4),(1,5),(4,8),(2,10),(3,15),(4,20),(8,24),(28,30),(0,40)}

def pairB : System :=
  {(1,2),(2,4),(2,5),(4,8),(4,10),(1,15),(8,20),(0,24),(26,30),(0,40)}

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem pairA_member : Member 10 pairA := by
  have ht : Test pairA 120 10 2 := by
    unfold Test Valid high divides Covered
    decide +kernel
  obtain ⟨hv,hd,hk,_,hc⟩ := ht.spec (by decide)
  have h : ∀ c ∈ pairA, ∃ x ∈ [5,10,16,20,72,48,24,8,88,0], ¬ Covered (pairA.erase c) x := by
    unfold Covered
    decide +kernel
  refine ⟨hv,hd,hk,hc,fun c hs h' => ?_⟩
  obtain ⟨x,_,hx⟩ := h c hs
  exact hx (h' x)

theorem pair_equivalent : Equivalent pairA pairB :=
  ⟨7,103,40,by decide +kernel,by decide +kernel⟩

theorem pairB_member : Member 10 pairB := pairA_member.transport pair_equivalent

theorem pair_primitive : Primitive 10 pairA ∧ Primitive 10 pairB :=
  ⟨primitive_of_odd ⟨(1,5),by decide,by decide⟩,primitive_of_odd ⟨(2,5),by decide,by decide⟩⟩

private theorem match_pair {a n : ℤ} {r t m : ℕ}
    (he : affine a n pairA = pairB) (ha : (r,m) ∈ pairA) (hb : (t,m) ∈ pairB) :
    a*r+n ≡ (t:ℤ) [ZMOD (m:ℤ)] := by
  have hc : act a n (r,m) ∈ pairB := he ▸ mem_image_of_mem _ ha
  have hd := pairB_member.2.1 hc hb rfl
  exact ((act_iff (by have := pairA_member.1 _ ha; omega) (pairB_member.1 _ hb).2).mp hd).2

theorem separate_tests_fail :
    (∀ n : ℤ, affine 1 n pairA ≠ pairB) ∧ (∀ a : ℤ, affine a 0 pairA ≠ pairB) := by
  constructor
  · intro n he
    have h₁ := match_pair he (by decide : (0,40) ∈ pairA) (by decide : (0,40) ∈ pairB)
    have h₂ := match_pair he (by decide : (1,5) ∈ pairA) (by decide : (2,5) ∈ pairB)
    norm_num [Int.ModEq] at h₁ h₂
    omega
  · intro a he
    have h := match_pair he (by decide : (3,15) ∈ pairA) (by decide : (1,15) ∈ pairB)
    norm_num [Int.ModEq] at h
    omega


/-- The 24 distinct translates and reflected translates of (2)
mentioned after Proposition 2.5. -/
def signedFive : Finset System :=
  (({1,-1} : Finset ℤ) ×ˢ range 12).image (fun q => affine q.1 q.2 five)

theorem signed_five :
    signedFive.card = 24 ∧ ∀ S ∈ signedFive,
      Member 5 S ∧ S.image Prod.snd = ({2,3,4,6,12} : Finset ℕ) := by
  refine ⟨by decide +kernel,?_⟩
  intro S hs
  obtain ⟨⟨a,n⟩,ha,rfl⟩ := mem_image.mp hs
  have hc : a.natAbs.Coprime (period five) := by
    rcases mem_insert.mp (mem_product.mp ha).1 with h|h
    · change a = 1 at h
      simp [h]
    · have h' : a = -1 := mem_singleton.mp h
      simp [h']
  refine ⟨five_member.affine hc n,?_⟩
  rw [affine,image_image]
  change five.image Prod.snd = _
  decide +kernel

end Early.Cover
