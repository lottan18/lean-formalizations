import Early.SumProductFamilies
import Mathlib.Data.Finset.Sym

/-! From unique unordered representations to the cardinality of a
sumset. Lemma 2.4 applies also when the two progressions in §3 lie
in the same orbit. Multiplying by one common power clears all
negative indices one might need to combine the progressions. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

section Count

variable {G : Type*} [AddCommMonoid G] [DecidableEq G] {A : Finset G}

def Sidon (A : Finset G) :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

def unorderedSum : Sym2 G → G := Sym2.lift ⟨(·+·),add_comm⟩

theorem sum_image (A : Finset G) : A + A = A.sym2.image unorderedSum := by
  rw [Finset.add_def,sym2_eq_image,image_image]
  rfl

private theorem twice_choose (k : ℕ) : 2 * Nat.choose (k+1) 2 = k^2+k := by
  have hd : 2 ∣ (k+1)*k := by
    by_cases h : 2 ∣ k
    · exact dvd_mul_of_dvd_right h _
    · exact dvd_mul_of_dvd_left (by omega) _
  rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_div_cancel' hd]
  ring

theorem sum_upper (A : Finset G) : 2 * (A+A).card ≤ A.card^2+A.card := by
  rw [sum_image,←twice_choose,←card_sym2]
  exact Nat.mul_le_mul_left _ card_image_le

theorem Sidon.count (h : Sidon A) : 2 * (A+A).card = A.card^2+A.card := by
  have hi : Set.InjOn unorderedSum (A.sym2 : Set (Sym2 G)) := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
    obtain ⟨ha',hb⟩ := mk_mem_sym2_iff.mp ha
    obtain ⟨hc',hd⟩ := mk_mem_sym2_iff.mp hc
    exact Sym2.eq_iff.mpr (h a ha' b hb c hc' d hd he)
  rw [sum_image,card_image_of_injOn hi,card_sym2,twice_choose]

end Count

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {r : ℚ} {x y : K} {A : Finset K} {u v m n : ℕ}

theorem scaled_sidon (hr : 1 < r) (hx : x ≠ 0)
    (h : ∀ a ∈ A, ∃ i : ℕ, a*(r:K)^v = x*(r:K)^i) : Sidon A := by
  intro a ha b hb c hc d hd he
  obtain ⟨i,hi⟩ := h a ha
  obtain ⟨j,hj⟩ := h b hb
  obtain ⟨k,hk⟩ := h c hc
  obtain ⟨l,hl⟩ := h d hd
  have h₀ : r^i+r^j=r^k+r^l := by
    apply Rat.cast_injective (α := K)
    push_cast
    apply mul_left_cancel₀ hx
    rw [mul_add,mul_add,←hi,←hj,←hk,←hl,←add_mul,←add_mul,he]
  have hne : (r:K)^v ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one (cast_ratio hr)))
  rcases pair_perm hr h₀ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨mul_right_cancel₀ hne (hi.trans hk.symm),mul_right_cancel₀ hne (hj.trans hl.symm)⟩
  · exact Or.inr ⟨mul_right_cancel₀ hne (hi.trans hl.symm),mul_right_cancel₀ hne (hj.trans hk.symm)⟩

theorem lemma_2_4_positive (hr : 1 < r) (hx : x ≠ 0)
    (h : A ⊆ geometric x (r:K) n) : Sidon A := by
  apply scaled_sidon (v := 0) hr hx
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp (h ha)
  exact ⟨i,by simp⟩

theorem same_orbit (hr : 1 < r) (hx : x ≠ 0) (h : ¬ Separate x y (r:K)) (m n : ℕ) :
    Sidon (geometric x (r:K) m ∪ geometric y (r:K) n) := by
  unfold Separate at h
  push Not at h
  obtain ⟨u,v,he⟩ := h
  apply scaled_sidon (v := v) hr hx
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ⟨i+v,by rw [pow_add,mul_assoc]⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact ⟨u+i,by rw [pow_add,←mul_assoc,he]; ring⟩

end Early.SumProduct
