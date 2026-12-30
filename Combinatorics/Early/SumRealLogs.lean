import Early.SumProductInverse
import Early.SumProductFamilies

/-! # Products of positive reals as sums of logarithms

Take the logarithm after dividing by the least element. The inverse
map is a fixed positive multiple of the exponential. It sends an
arithmetic progression to a geometric progression of the same size. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct

/-- A positive set with an integer exponent model, recording the
cardinalities needed for Freiman's theorem on the exponents. -/
def GeometricModel (A : Finset ℝ) : Prop :=
  ∃ (x r : ℝ) (S : Finset ℕ), 0 < x ∧ 1 < r ∧ (∀ i ∈ S, 0 < i) ∧
    S.card = A.card ∧ (S+S).card = (A*A).card ∧ A = S.image (fun i => x*r^i)

def TwoRealGP (A : Finset ℝ) : Prop :=
  ∃ (x y r : ℝ) (m n : ℕ), 0 < x ∧ 0 < y ∧ 1 < r ∧ 0 < m ∧ 0 < n ∧
    Disjoint (geometric x r m) (geometric y r n) ∧ A = geometric x r m ∪ geometric y r n

namespace RealLogs
variable {A B C : Finset ℝ} {m : ℝ}

def restore (m x : ℝ) := m * Real.exp x

theorem restore_inj (hm : 0 < m) : Function.Injective (restore m) :=
  fun _ _ he => Real.exp_injective (mul_left_cancel₀ hm.ne' he)

theorem product_image (m : ℝ) (C : Finset ℝ) :
    C.image (restore m) * C.image (restore m) = (C+C).image (restore (m*m)) := by
  have h (u w : ℝ) : restore (m*m) (u+w) = restore m u * restore m w := by
    rw [restore,restore,restore,Real.exp_add]
    ring
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨u+w,mem_add.mpr ⟨u,hu,w,hw,rfl⟩,h u w⟩
  · intro hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨u,hu,w,hw,rfl⟩ := mem_add.mp ht
    exact mem_mul.mpr ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hw,(h u w).symm⟩

theorem normalize (hp : ∀ a ∈ A, 0 < a) (hk : 1 ≤ A.card) :
    ∃ (m : ℝ) (B : Finset ℝ), 0 < m ∧ (∀ b ∈ B, 0 < b) ∧ B.card + 1 = A.card ∧
      (insert 0 B + insert 0 B).card = (A*A).card ∧ A = (insert 0 B).image (restore m) := by
  have hA : A.Nonempty := card_pos.mp hk
  let m := A.min' hA
  have hm : 0 < m := hp _ (min'_mem A hA)
  let C := A.image fun a => Real.log (a/m)
  have hmem : 0 ∈ C := mem_image.mpr ⟨m,min'_mem A hA,by rw [div_self hm.ne',Real.log_one]⟩
  let B := C.erase 0
  have he : insert 0 B = C := insert_erase hmem
  have hr : A = (insert 0 B).image (restore m) := by
    rw [he]
    unfold C
    rw [image_image]
    conv_lhs => rw [← image_id (s:=A)]
    apply image_congr
    intro a ha
    change a = m * Real.exp (Real.log (a/m))
    rw [Real.exp_log (div_pos (hp a ha) hm),mul_div_cancel₀ _ hm.ne']
  refine ⟨m,B,hm,?_,?_,?_,hr⟩
  · intro b hb
    obtain ⟨hb0,hb⟩ := mem_erase.mp hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact lt_of_le_of_ne (Real.log_nonneg ((one_le_div hm).mpr (min'_le A _ ha))) hb0.symm
  · rw [hr,card_image_of_injective _ (restore_inj hm),card_insert_of_notMem (notMem_erase _ _)]
  · rw [hr,product_image,card_image_of_injective _ (restore_inj (mul_pos hm hm))]

theorem restore_seg (m x d : ℝ) (n : ℕ) :
    (seg x d n).image (restore m) = geometric (restore m x) (Real.exp d) n := by
  rw [seg,image_image,geometric]
  apply image_congr
  intro i _
  change m * Real.exp (x + (i:ℝ)*d) = m * Real.exp x * Real.exp d^i
  rw [Real.exp_add,Real.exp_nat_mul,mul_assoc]

theorem two_of_AP (hm : 0 < m) (he : A = C.image (restore m)) (ht : TwoAP C) : TwoRealGP A := by
  obtain ⟨x,y,d,hd,l,n,hl,hn,hdis,h⟩ := ht
  refine ⟨restore m x,restore m y,Real.exp d,l,n,mul_pos hm (Real.exp_pos _),
    mul_pos hm (Real.exp_pos _),Real.one_lt_exp_iff.mpr hd,hl,hn,?_,?_⟩
  · rw [← restore_seg,← restore_seg]
    exact (disjoint_image (restore_inj hm)).mpr hdis
  · rw [he,h,image_union,restore_seg,restore_seg]

end RealLogs
end Early.SumProduct
end
