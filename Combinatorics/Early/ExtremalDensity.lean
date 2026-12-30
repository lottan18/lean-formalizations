import Early.DyadicChain
import Mathlib.Tactic.Positivity

/-! Complete the proof of Theorem 2.1. Index the two half-lines
separately from zero and use the larger of their upper densities.
The additive constants in prefix_bound cover bounded sides of the
intervals, which need not both tend to infinity. -/
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Early.Differences
variable {X : ℕ → Prop}

def initialSet (A : Set ℕ) (n : ℕ) := (range n).filter (· ∈ A)
def ratio (A : Set ℕ) (n : ℕ) : ℝ := (initialSet A n).card / (n:ℝ)
def upperDensity (A : Set ℕ) := limsup (ratio A) atTop
def Avoids (X : ℕ → Prop) (A : Set ℕ) := ∀ a ∈ A, ∀ b ∈ A, b < a → ¬X (a-b)
def mu (X : ℕ → Prop) := sSup {u | ∃ A, Avoids X A ∧ upperDensity A = u}

lemma prefix_size (A : Set ℕ) (n : ℕ) : (initialSet A n).card ≤ n :=
  (card_le_card (filter_subset _ _)).trans_eq (card_range n)

lemma ratio_bdd (A : Set ℕ) : IsBoundedUnder (· ≤ ·) atTop (ratio A) := by
  apply isBoundedUnder_of_eventually_le (a:=(1:ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (div_le_one (by positivity : (0:ℝ)<n)).mpr (Nat.cast_le.mpr (prefix_size A n))

lemma upper_nonneg (A : Set ℕ) : 0 ≤ upperDensity A := by
  apply le_limsup_of_le (ratio_bdd A)
  intro b h
  obtain ⟨n,hn⟩ := h.exists
  exact le_trans (by unfold ratio; positivity : 0 ≤ ratio A n) hn

theorem upper_le {A : Set ℕ} (ha : Avoids X A) : upperDensity A ≤ density X := by
  have h (n : ℕ) : ratio A n ≤ (D X n:ℝ) / n := by
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ((max_spec X n).1 _
      (filter_subset _ _) ?_)) (by positivity)
    exact fun a h b k => ha _ (mem_filter.mp h).2 _ (mem_filter.mp k).2
  have ht := to_density X
  rw [← ht.limsup_eq]
  apply limsup_le_limsup (Eventually.of_forall h) _ ht.isBoundedUnder_le
  exact (isBoundedUnder_of_eventually_ge (a:=(0:ℝ))
    (Eventually.of_forall (fun n => by unfold ratio; positivity))).isCoboundedUnder_le

lemma prefix_bound {A : Set ℕ} {b : ℝ} (ha : upperDensity A < b) :
    ∃ C : ℝ, ∀ n : ℕ, ((initialSet A n).card:ℝ) ≤ b*n + C := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt ha (ratio_bdd A))
  have hb := (upper_nonneg A).trans_lt ha
  refine ⟨m+1,fun n => ?_⟩
  by_cases h : m < n
  · have ht := (div_lt_iff₀ (by exact_mod_cast (Nat.zero_le m).trans_lt h : (0:ℝ)<n)).mp (hm n h.le)
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hu : ((initialSet A n).card:ℝ) ≤ m := by exact_mod_cast (prefix_size A n).trans (le_of_not_gt h)
  linarith [mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) n)]

def total (s : ℕ → Finset ℕ) : Set ℕ := {x | ∃ j, x ∈ s j}

lemma free_total {s : ℕ → Finset ℕ} (hf : ∀ j, Free X (s j)) (hs : ∀ j, s j ⊆ s (j+1)) :
    Avoids X (total s) := by
  have hm : Monotone s := monotone_nat_of_le_succ hs
  rintro x ⟨i,hi⟩ y ⟨j,hj⟩
  exact hf (max i j) _ (hm (le_max_left i j) hi) _ (hm (le_max_right i j) hj)

lemma prefix_total {s : ℕ → Finset ℕ} {i n : ℕ} (hs : s i ⊆ range n) :
    ((s i).card:ℝ) ≤ (initialSet (total s) n).card :=
  Nat.cast_le.mpr (card_le_card (fun _ hx => mem_filter.mpr ⟨hs hx,⟨i,hx⟩⟩))

theorem attaining (X : ℕ → Prop) : ∃ A, Avoids X A ∧ upperDensity A = density X := by
  obtain ⟨s,l,hl,hg,hstep⟩ := chain_exists X
  let R := fun j => right (s j) (l j)
  let L := fun j => left (s j) (l j)
  have hm (j : ℕ) : R j ⊆ R (j+1) ∧ L j ⊆ L (j+1) := by
    obtain ⟨b,hb,h⟩ := hstep j
    unfold R L
    rw [hb]
    exact sides_grow h
  have hr := free_total (s:=R) (fun j => (sides_free X (hg j).2.1).1) (fun j => (hm j).1)
  have ht := free_total (s:=L) (fun j => (sides_free X (hg j).2.1).2) (fun j => (hm j).2)
  by_cases h : density X ≤ upperDensity (total R)
  · exact ⟨_,hr,le_antisymm (upper_le hr) h⟩
  refine ⟨_,ht,le_antisymm (upper_le ht) ?_⟩
  by_contra! h'
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt (lt_of_not_ge h) h')
  obtain ⟨C,hC⟩ := prefix_bound (lt_of_le_of_lt (le_max_left _ _) hb)
  obtain ⟨B,hB⟩ := prefix_bound (lt_of_le_of_lt (le_max_right _ _) hb)
  obtain ⟨j,hj⟩ := exists_nat_gt ((C+B)/(density X-b))
  have hpow : (j:ℝ) ≤ (↑(2^j:ℕ):ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
  have hh := (div_lt_iff₀ (sub_pos.mpr hb')).mp (hj.trans_le hpow)
  obtain ⟨hR,hL⟩ := sides_range (l:=l j) (hg j).1
  have h₁ := (prefix_total (s:=R) (i:=j) hR).trans (hC _)
  have h₂ := (prefix_total (s:=L) (i:=j) hL).trans (hB _)
  rw [Nat.cast_sub (hl j)] at h₁
  have he : ((R j).card:ℝ) + (L j).card = (s j).card := by
    exact_mod_cast sides_card (s j) (l j)
  linarith [(hg j).2.2]

theorem theorem_2_1 (X : ℕ → Prop) :
    Tendsto (fun n => (D X n:ℝ) / n) atTop (𝓝 (mu X)) ∧
    ∃ A, Avoids X A ∧ upperDensity A = mu X := by
  obtain ⟨A,hA,he⟩ := attaining X
  have hmax : IsGreatest {u | ∃ B, Avoids X B ∧ upperDensity B = u} (density X) := by
    refine ⟨⟨A,hA,he⟩,?_⟩
    rintro _ ⟨B,hB,rfl⟩
    exact upper_le hB
  rw [show mu X = density X from hmax.csSup_eq]
  exact ⟨to_density X,A,hA,he⟩

/-- Signed forbidden differences as in the paper. The zero distance
never enters either maximum. -/
def signed (S : Set ℤ) (n : ℕ) : Prop := (n:ℤ) ∈ S ∨ -(n:ℤ) ∈ S

theorem theorem_2_1_signed (S : Set ℤ) :
    Tendsto (fun n => (D (signed S) n:ℝ) / n) atTop (𝓝 (mu (signed S))) ∧
    ∃ A, Avoids (signed S) A ∧ upperDensity A = mu (signed S) :=
  theorem_2_1 (signed S)
end Early.Differences
