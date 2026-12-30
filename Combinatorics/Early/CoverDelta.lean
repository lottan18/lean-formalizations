import Early.CoverMinimum

/-! The doubling construction, Proposition 2.9 and Corollary 2.10. -/
open Finset
namespace Early.Cover

def twice (c : Class) : Class := (2*c.1,2*c.2)
def delta (S : System) := insert (1,2) (S.image twice)

variable {S : System} {k : ℕ}

theorem twice_injective : Function.Injective twice := by
  rintro ⟨x,y⟩ ⟨a,b⟩ h
  simp [twice] at h
  exact Prod.ext h.1 h.2

theorem odd_ne (c : Class) : (1,2) ≠ twice c := by simp [twice]; omega

theorem odd_not_mem (S : System) : (1,2) ∉ S.image twice := by
  intro h
  obtain ⟨c,_,he⟩ := mem_image.mp h
  exact odd_ne c he.symm

theorem delta_valid (h : Valid S) : Valid (delta S) := by
  intro c hc
  rcases mem_insert.mp hc with rfl | h'
  · simp
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h'
  obtain ⟨hm,hr⟩ := h _ hd
  simp only [twice]
  omega

theorem delta_card (S : System) : (delta S).card = S.card+1 := by
  rw [delta,card_insert_of_notMem (odd_not_mem _),card_image_of_injective _ twice_injective]

theorem delta_distinct (hv : Valid S) : Distinct (delta S) ↔ Distinct S := by
  constructor
  · intro h c hc d hd he
    exact twice_injective (h (show twice c ∈ delta S from mem_insert_of_mem (mem_image_of_mem _ hc))
      (mem_insert_of_mem (mem_image_of_mem _ hd)) (by simp [twice,he]))
  · intro h c hc d hd he
    rcases mem_insert.mp hc with rfl|hc
    · rcases mem_insert.mp hd with rfl|hd
      · rfl
      obtain ⟨d',hd',rfl⟩ := mem_image.mp hd
      have := (hv d' hd').1
      simp only [twice] at he
      omega
    obtain ⟨c',hc',rfl⟩ := mem_image.mp hc
    rcases mem_insert.mp hd with rfl|hd
    · have := (hv c' hc').1
      simp only [twice] at he
      omega
    obtain ⟨d',hd',rfl⟩ := mem_image.mp hd
    exact congrArg twice (h hc' hd' (Nat.mul_left_cancel (by decide : 0 < 2) he))

theorem delta_covers : Covers (delta S) ↔ Covers S := by
  constructor
  · intro h x
    obtain ⟨c,hc,he⟩ := h (2*x)
    rcases mem_insert.mp hc with rfl | hc
    · simp [Meets] at he
    obtain ⟨c',hc',rfl⟩ := mem_image.mp hc
    simp [Meets,twice,Nat.mul_mod_mul_left] at he
    exact ⟨c',hc',he⟩
  · intro h x
    rcases Nat.mod_two_eq_zero_or_one x with he|ho
    · obtain ⟨c,hc,hx⟩ := h (x/2)
      refine ⟨twice c,mem_insert_of_mem (mem_image_of_mem _ hc),?_⟩
      have hu := congrArg (2 * ·) (show x/2 % c.2 = c.1 from hx)
      rw [←Nat.mul_mod_mul_left,Nat.two_mul_div_two_of_even (Nat.even_iff.mpr he)] at hu
      exact hu
    · exact ⟨(1,2),mem_insert_self _ _,ho⟩

theorem delta_minimal (hv : Valid S) : Irredundant (delta S) ↔ Irredundant S := by
  have he (c : Class) : (delta S).erase (twice c) = delta (S.erase c) := by
    rw [delta,delta,erase_insert_of_ne (odd_ne c),image_erase twice_injective]
  constructor
  · intro h c hc hu
    exact h (twice c) (mem_insert_of_mem (mem_image_of_mem _ hc))
      (by rw [he,delta_covers]; exact hu)
  · intro h c hc hu
    rcases mem_insert.mp hc with rfl|hc
    · rw [delta,erase_insert (odd_not_mem S)] at hu
      obtain ⟨d,hd,he⟩ := hu 1
      obtain ⟨d',hd',rfl⟩ := mem_image.mp hd
      have ht := (show 1 < 2*d'.2 by have := (hv d' hd').1; omega)
      simp [Meets,twice,Nat.mod_eq_of_lt ht] at he
      omega
    obtain ⟨c',hc',rfl⟩ := mem_image.mp hc
    rw [he,delta_covers] at hu
    exact h _ hc' hu

theorem proposition_2_9 (hv : Valid S) : Member (k+1) (delta S) ↔ Member k S := by
  simp only [Member,delta_card,delta_valid hv,hv,delta_distinct hv,delta_covers,
    delta_minimal hv,Nat.add_right_cancel_iff,true_and]

theorem corollary_2_10 (h : 5 ≤ k) : ∃ S, Member k S := by
  induction k,h using Nat.le_induction with
  | base => exact ⟨five,five_member⟩
  | succ k hk ih =>
    obtain ⟨S,hS⟩ := ih
    exact ⟨delta S,(proposition_2_9 hS.1).mpr hS⟩

end Early.Cover
