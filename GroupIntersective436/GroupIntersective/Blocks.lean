import GroupIntersective.ResidueFourier

/-! Partition of the residue classes in Lemma 5.4 into progressions of
step s=λ(q). Induction on the length cuts off successive blocks of
length M, leaving the last block of length between M and 2M-1. -/
noncomputable section
open Finset GroupIntersective.Sieve
namespace GroupIntersective

def block (x : ℤ) (s n : ℕ) : Finset ℤ :=
  (Icc 1 (n:ℤ)).image fun i => x + (s:ℤ)*i

theorem mem_block {x y : ℤ} {s n : ℕ} :
    y ∈ block x s n ↔ ∃ i : ℤ, (1 ≤ i ∧ i ≤ n) ∧ x + (s:ℤ)*i = y := by
  simp only [block,mem_image,mem_Icc]

theorem block_card (x : ℤ) {s : ℕ} (hs : 0 < s) (n : ℕ) : (block x s n).card = n := by
  rw [block,card_image_of_injective]
  · simp [Int.card_Icc]
  intro i j he
  exact mul_left_cancel₀ (by positivity : (s:ℤ) ≠ 0) (add_left_cancel he)

theorem block_pullback (A : Finset ℤ) (x : ℤ) {s : ℕ} (hs : 0 < s) (n : ℕ) :
    (block x s n ∩ A).card = (pullback A x s n).card := by
  symm
  apply card_bij (fun i _ => x + (s:ℤ)*i)
  · intro i hi
    obtain ⟨hm,ha⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨mem_image.mpr ⟨i,hm,rfl⟩,ha⟩
  · intro i _ j _ he
    exact mul_left_cancel₀ (by positivity : (s:ℤ) ≠ 0) (add_left_cancel he)
  · intro j hj
    obtain ⟨hmem,ha⟩ := mem_inter.mp hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
    exact ⟨i,mem_filter.mpr ⟨hi,ha⟩,rfl⟩

theorem block_split (x : ℤ) {s : ℕ} (hs : 0 < s) (m n : ℕ) :
    block x s (m+n) = block x s m ∪ block (x + s*(m:ℤ)) s n ∧
      Disjoint (block x s m) (block (x + s*(m:ℤ)) s n) := by
  constructor
  · ext y
    simp only [mem_union,mem_block,Nat.cast_add]
    constructor
    · rintro ⟨i,hi,rfl⟩
      by_cases h : i ≤ m
      · exact Or.inl ⟨i,⟨hi.1,h⟩,rfl⟩
      · exact Or.inr ⟨i-m,by omega,by ring⟩
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact ⟨i,by omega,rfl⟩
      · exact ⟨m+i,by omega,by ring⟩
  · apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨i,hi,rfl⟩ := mem_block.mp hy
    obtain ⟨j,hj,h⟩ := mem_block.mp hz
    have he : (m:ℤ)+j = i := by
      apply mul_left_cancel₀ (by positivity : (s:ℤ) ≠ 0)
      rw [mul_add]; linarith
    omega

theorem block_induction {P : Finset ℤ → Prop} {X : ℝ} {s M : ℕ}
    (hs : 0 < s) (hM : 0 < M)
    (hu : ∀ A B : Finset ℤ, Disjoint A B → P A → P B → P (A ∪ B))
    (hb : ∀ (x : ℤ) (n : ℕ), M ≤ n → n < 2*M → block x s n ⊆ box X → P (block x s n))
    (x : ℤ) (n : ℕ) (hn : M ≤ n) (h : block x s n ⊆ box X) : P (block x s n) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hsmall : n < 2*M
    · exact hb x n hn hsmall h
    have hmn := block_split x hs M (n-M)
    rw [Nat.add_sub_of_le hn] at hmn
    rw [hmn.1] at h ⊢
    apply hu _ _ hmn.2
    · exact hb x M le_rfl (by omega) (union_subset_iff.mp h).1
    · exact ih (n-M) (by omega) _ (by omega) (union_subset_iff.mp h).2

theorem box_spanI (X : ℝ) : box X = spanI 0 X := by
  ext n
  simp only [box,spanI,mem_Icc,mem_Ioc,Int.floor_zero]
  omega

theorem fiber_block {s : ℕ} [NeZero s] (b : ZMod s) {X : ℝ} (hx : 0 ≤ X) :
    ∃ x : ℤ, fiber (box X) b = block x s (fiber (box X) b).card := by
  let v : ℤ := b.val
  let l := ⌊((0:ℝ)-v)/s⌋
  let u := ⌊(X-v)/s⌋
  let n := (u-l).toNat
  have hs : 0 < s := NeZero.pos _
  have hle : l ≤ u := Int.floor_mono (div_le_div_of_nonneg_right
    (sub_le_sub_right hx _) (by positivity))
  have hn : (n:ℤ) = u-l := Int.toNat_of_nonneg (by omega)
  let x := v+(s:ℤ)*l
  have he : fiber (box X) b = block x s n := by
    ext y
    rw [fiber,box_spanI,mem_filter,mem_block]
    constructor
    · rintro ⟨hy,hb⟩
      have hv : v ≡ y [ZMOD (s:ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp [v,hb]
      obtain ⟨m,hm⟩ := Int.modEq_iff_dvd.mp hv
      have he : v + s*m = y := by linarith
      have hmem : m ∈ scaledI 0 X s v := (mem_scaledI hs).mpr (he.symm ▸ hy)
      have ht : l < m ∧ m ≤ u := mem_Ioc.mp hmem
      exact ⟨m-l,by omega,by unfold x; rw [← he]; ring⟩
    · rintro ⟨i,hi,rfl⟩
      rw [show x+(s:ℤ)*i = v+s*(l+i) by unfold x; ring]
      refine ⟨(mem_scaledI hs).mp (mem_Ioc.mpr (show l < l+i ∧ l+i ≤ u by omega)),?_⟩
      simp [v]
  exact ⟨x,by rw [he,block_card x hs]⟩

end GroupIntersective
