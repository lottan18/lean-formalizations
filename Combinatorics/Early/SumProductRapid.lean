import Early.SumProductFamilies
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.IntervalCases

/-! Lemma 3.8. Removing the two largest entries at each step gives
exactly the alternating rows of the displayed sums. We assume at
least two elements, as required for the initial row. -/
open Finset
open scoped Pointwise
namespace Early.SumProduct

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x y R : K} {A B : Finset K} {m n k : ℕ}

def Rapid (A : Finset K) := (∀ a ∈ A, 0 < a) ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a<b → b<c → 2*a ≤ c

omit [IsStrictOrderedRing K] in
theorem Rapid.mono (h : Rapid A) (hs : B ⊆ A) : Rapid B :=
  ⟨fun _ ha => h.1 _ (hs ha),fun _ ha _ hb _ hc => h.2 _ (hs ha) _ (hs hb) _ (hs hc)⟩

theorem geometric_double (hx : 0 < x) (hr : 2 ≤ R)
    {a b : K} (ha : a ∈ geometric x R m) (hb : b ∈ geometric x R m) (h : a < b) :
    2*a ≤ b := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  have hs := gp_strict hx (show 1 < R by linarith)
  have hij : i+1 ≤ j := hs.lt_iff_lt.mp h
  calc
    _ ≤ R*(x*R^i) := mul_le_mul_of_nonneg_right hr
      (mul_nonneg hx.le (pow_nonneg (by linarith) _))
    _ = x*R^(i+1) := by rw [pow_succ]; ring
    _ ≤ _ := hs.monotone hij

theorem rapid_union (hx : 0 < x) (hy : 0 < y) (hr : 2 ≤ R) (m n : ℕ) :
    Rapid (geometric x R m ∪ geometric y R n) := by
  have h : 1 < R := by linarith
  refine ⟨fun _ ha => (mem_union.mp ha).elim (gp_pos hx h) (gp_pos hy h),?_⟩
  intro a ha b hb c hc hab hbc
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact (geometric_double hx hr ha hb hab).trans hbc.le
  · rcases mem_union.mp hc with hc|hc
    · exact geometric_double hx hr ha hc (hab.trans hbc)
    · linarith [geometric_double hy hr hb hc hbc]
  · rcases mem_union.mp hc with hc|hc
    · linarith [geometric_double hx hr hb hc hbc]
    · exact geometric_double hy hr ha hc (hab.trans hbc)
  · exact (geometric_double hy hr ha hb hab).trans hbc.le

theorem Rapid.remove_two (h : Rapid A) (hk : 2 ≤ A.card) :
    ∃ B ⊆ A, B.card+2=A.card ∧ (B+B).card + A.card ≤ (A+A).card := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  let z := A.max' hn
  have hz : z ∈ A := max'_mem _ _
  let C := A.erase z
  have hC : C.card = A.card-1 := card_erase_of_mem hz
  have hc : C.Nonempty := card_pos.mp (by omega)
  let y := C.max' hc
  have hy : y ∈ C := max'_mem _ _
  let B := C.erase y
  have hB : B.card = C.card-1 := card_erase_of_mem hy
  have ht : B ⊆ A := (erase_subset y C).trans (erase_subset z A)
  have hyz : y < z := lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hy).2) (mem_erase.mp hy).1
  have hsmall (b : K) (hb : b ∈ B) : 2*b ≤ z := by
    have hby : b < y := lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hb).2) (mem_erase.mp hb).1
    exact h.2 _ (ht hb) _ (mem_erase.mp hy).2 _ hz hby hyz
  have hd : Disjoint (B+B) (A.image (z+·)) := by
    apply disjoint_left.mpr
    intro s hs h'
    obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp hs
    obtain ⟨c,hc,he'⟩ := mem_image.mp h'
    linarith [hsmall a ha,hsmall b hb,h.1 c hc]
  have hu : (B+B) ∪ (A.image (z+·)) ⊆ A+A := by
    intro s hs
    rcases mem_union.mp hs with hs|hs
    · obtain ⟨a,ha,b,hb,he⟩ := mem_add.mp hs
      exact mem_add.mpr ⟨a,ht ha,b,ht hb,he⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
      exact add_mem_add hz ha
  have hj := card_le_card hu
  rw [card_union_of_disjoint hd,card_image_of_injective _ (add_right_injective z)] at hj
  exact ⟨B,ht,by omega,hj⟩

theorem Rapid.bound (h : Rapid A) (he : A.card = k) (hk : 2 ≤ k) :
    (k+1)^2 + 3 ≤ 4*(A+A).card := by
  induction k using Nat.strong_induction_on generalizing A with
  | h k ih =>
    by_cases hl : k ≤ 3
    · have hn := card_pos.mp (show 0 < A.card by omega)
      have ht := cauchy_davenport_add_of_linearOrder_isCancelAdd hn hn
      interval_cases k <;> norm_num <;> omega
    obtain ⟨B,hs,hb,hu⟩ := h.remove_two (by omega)
    have ht := ih B.card (by omega) (h.mono hs) rfl (by omega)
    rw [←he,←hb]
    rw [←hb] at hu
    nlinarith

theorem lemma_3_8 (hx : 0 < x) (hy : 0 < y) (hr : 2 ≤ R) (hk : 2 ≤ k)
    (he : (geometric x R m ∪ geometric y R n).card = k) :
    let A := geometric x R m ∪ geometric y R n
    (k+1)^2 + 3 ≤ 4*(A+A).card := (rapid_union hx hy hr m n).bound he hk

end Early.SumProduct
