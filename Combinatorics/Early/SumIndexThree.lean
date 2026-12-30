import Early.SumIndexPositive

/-! The integer formulations of Theorems 2.1 and 3.1 of arXiv:2307.06874. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct

def arithmetic (x d : ℤ) (n : ℕ) : Finset ℤ :=
  (range n).image (fun i : ℕ => x + (i:ℤ)*d)

namespace Index

def translate (c : ℤ) (i : ℕ) : ℤ := c+i

theorem translate_inj (c : ℤ) : Function.Injective (translate c) :=
  fun _ _ he => Nat.cast_injective (add_left_cancel he)

theorem translate_segment (c : ℤ) (x d n : ℕ) :
    (segment x d n).image (translate c) = arithmetic (c+x) d n := by
  rw [segment,image_image,arithmetic]
  apply image_congr
  intro i _
  simp [translate,add_assoc]

theorem translate_sum (c : ℤ) (A : Finset ℕ) :
    A.image (translate c) + A.image (translate c) = (A+A).image (translate (c+c)) := by
  have he (i j : ℕ) : translate c i + translate c j = translate (c+c) (i+j) := by
    simp only [translate,Nat.cast_add]
    abel
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,mem_add.mpr ⟨_,hi,_,hj,rfl⟩,(he i j).symm⟩
  intro hz
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hk
  exact mem_add.mpr ⟨_,mem_image_of_mem _ hi,_,mem_image_of_mem _ hj,he i j⟩

theorem positive_model {A : Finset ℤ} (h : A.Nonempty) :
    ∃ (c : ℤ) (S : Finset ℕ), (∀ i ∈ S, 0 < i) ∧ S.card = A.card ∧
      (S+S).card = (A+A).card ∧ A = S.image (translate c) := by
  let c := A.min' h - 1
  let S := A.image fun a => (a-c).toNat
  have hc (a) (ha : a ∈ A) : 0 < a-c := by
    have := min'_le A _ ha
    unfold c
    omega
  have he : A = S.image (translate c) := by
    unfold S
    rw [image_image]
    conv_lhs => rw [← image_id (s:=A)]
    apply image_congr
    intro a ha
    rw [Function.comp_apply,translate,Int.toNat_of_nonneg (hc _ ha).le,id_eq]
    abel
  refine ⟨c,S,?_,?_,?_,he⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have := hc _ ha
    omega
  · rw [he,card_image_of_injective _ (translate_inj _)]
  rw [he,translate_sum,card_image_of_injective _ (translate_inj _)]

end Index
open Index

/-- The 3k−4 theorem, Theorem 2.1, transferred back from the
positive integer model by undoing the translation. -/
theorem theorem_2_1 {A : Finset ℤ} {b : ℕ}
    (he : (A+A).card = 2*A.card-1+b) (hs : (A+A).card ≤ 3*A.card-4) :
    ∃ x d : ℤ, 0 < d ∧ A ⊆ arithmetic x d (A.card+b) := by
  by_cases ha : A.Nonempty
  · obtain ⟨c,S,hp,hk',hs',he'⟩ := positive_model ha
    have := card_pos.mpr ha
    obtain ⟨a,d,M,C,_,hd,_,hb,_,hf,hM⟩ := Freiman.progression hp (by omega) (by omega)
    have ht : S ⊆ segment a d (A.card+b) := by
      intro z hz
      rw [hf] at hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      have := hb _ hi
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
    refine ⟨c+a,d,Nat.cast_pos.mpr hd,?_⟩
    conv_lhs => rw [he']
    rw [← translate_segment]
    exact image_mono _ ht
  rw [not_nonempty_iff_eq_empty.mp ha]
  exact ⟨0,1,one_pos,empty_subset _⟩

/-- Freiman's 3k−3 theorem, Theorem 3.1. -/
theorem theorem_3_1 {A : Finset ℤ} (hk : 7 ≤ A.card) (hs : (A+A).card ≤ 3*A.card-3) :
    (∃ x d : ℤ, 0 < d ∧ A ⊆ arithmetic x d (2*A.card+1)) ∨
    (∃ (x y d : ℤ) (m n : ℕ), 0 < d ∧ 0 < m ∧ 0 < n ∧
      Disjoint (arithmetic x d m) (arithmetic y d n) ∧
      A = arithmetic x d m ∪ arithmetic y d n) := by
  obtain ⟨c,S,hp,hk',hs',he⟩ := positive_model (A:=A) (card_pos.mp (by omega))
  rcases positive_three hp (by omega) (by omega) with ⟨a,d,hd,ha⟩|⟨a,b,d,m,n,hd,hm,hn,hj,h⟩
  · left
    refine ⟨c+a,d,Nat.cast_pos.mpr hd,?_⟩
    have ht : S ⊆ segment a d (2*A.card+1) :=
      ha.trans (image_mono _ (range_mono (by omega)))
    conv_lhs => rw [he]
    rw [← translate_segment]
    exact image_mono _ ht
  right
  refine ⟨c+a,c+b,d,m,n,Nat.cast_pos.mpr hd,hm,hn,?_,?_⟩
  · rw [← translate_segment,← translate_segment]
    exact (disjoint_image (translate_inj c)).mpr hj
  rw [he,h,image_union,translate_segment,translate_segment]

end Early.SumProduct
end
