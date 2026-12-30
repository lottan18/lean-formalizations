import Early.Differences
import Mathlib.Analysis.Subadditive
import Mathlib.Order.KonigLemma
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-! Theorem 2.1 of arXiv:2508.03650v1, dyadic half selection.
For arbitrary X ⊆ ℤ one forbids distance d precisely when d or −d lies
in X. Finite intervals and the positive half-line are indexed from zero.
Subadditivity (Lemma 3.1) is the paper's partition bound on the limit. -/
noncomputable section
open Finset Filter
open scoped Classical Topology
namespace Early.Differences

variable (X : ℕ → Prop)

def candidates (n : ℕ) := (range n).powerset.filter (Free X)
def D (n : ℕ) := (candidates X n).sup card

theorem max_spec (n : ℕ) : Sharp X n (D X n) := by
  have he : (candidates X n).Nonempty := ⟨∅,by simp [candidates,Free]⟩
  obtain ⟨s,hs,hs'⟩ := exists_mem_eq_sup _ he card
  exact ⟨fun A ha hf => le_sup (f:=card) (mem_filter.mpr ⟨mem_powerset.mpr ha,hf⟩),
    s,mem_powerset.mp (mem_filter.mp hs).1,(mem_filter.mp hs).2,hs'.symm⟩

theorem lemma_3_1 (m n : ℕ) : D X (m+n) ≤ D X m + D X n := by
  obtain ⟨A,ha,hf,he⟩ := (max_spec X (m+n)).2
  rw [← he]
  exact ((max_spec X m).1.add (max_spec X n).1) A ha hf

theorem subadd : Subadditive (fun n => (D X n:ℝ)) :=
  fun m n => by dsimp; exact_mod_cast lemma_3_1 X m n

theorem bdd : BddBelow (Set.range (fun n => (D X n:ℝ) / n)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  positivity

def density := (subadd X).lim

theorem to_density : Tendsto (fun n => (D X n:ℝ) / n) atTop (𝓝 (density X)) :=
  (subadd X).tendsto_lim (bdd X)

def good (j : ℕ) := (candidates X (2^j)).filter fun s => density X * (↑(2^j:ℕ):ℝ) ≤ s.card
abbrev Block (j : ℕ) := ↥(good X j)

instance (j : ℕ) : Nonempty (Block X j) := by
  obtain ⟨A,ha,hf,he⟩ := (max_spec X (2^j)).2
  have hl : density X ≤ (D X (2^j):ℝ) / (↑(2^j:ℕ):ℝ) :=
    (subadd X).lim_le_div (bdd X) (by positivity)
  exact ⟨⟨A,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ha,hf⟩,
    by rw [he]; exact (le_div_iff₀ (by positivity)).mp hl⟩⟩⟩

theorem spec_block {j : ℕ} (s : Block X j) :
    s.val ⊆ range (2^j) ∧ Free X s.val ∧ density X * (↑(2^j:ℕ):ℝ) ≤ s.val.card := by
  have ⟨h,k⟩ := mem_filter.mp s.property
  exact ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2,k⟩

theorem half (j : ℕ) (s : Block X (j+1)) :
    ∃ t : Block X j, ∃ b ≤ 2^j, ∀ x ∈ t.val, x+b ∈ s.val := by
  obtain ⟨ha,hf,hc⟩ := spec_block X s
  let m := 2^j
  let L := s.val.filter fun x => x < m
  let R := s.val.filter fun x => ¬x < m
  have hsum : (L.card:ℝ) + R.card = s.val.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=s.val) (fun x => x < m)
  by_cases h : density X * (m:ℝ) ≤ L.card
  · have hl : L ⊆ range m := fun x hx => mem_range.mpr (mem_filter.mp hx).2
    have hlf : Free X L := fun a h₁ b h₂ => hf _ (mem_filter.mp h₁).1 _ (mem_filter.mp h₂).1
    exact ⟨⟨L,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hl,hlf⟩,h⟩⟩,
      0,Nat.zero_le _,fun _ hx => (mem_filter.mp hx).1⟩
  let T := R.image fun x => x-m
  have liftT (x) (hx : x ∈ T) : x+m ∈ s.val := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have ⟨h₁,h₂⟩ := mem_filter.mp hy
    rwa [Nat.sub_add_cancel (le_of_not_gt h₂)]
  have ht : T ⊆ range m := by
    intro x hx
    have hu : x+m < 2^j*2 := by rw [← pow_succ]; exact mem_range.mp (ha (liftT _ hx))
    apply mem_range.mpr
    unfold m at *
    omega
  have htf : Free X T := by
    intro x hx y hy hl
    simpa only [show x+m-(y+m)=x-y by omega] using hf _ (liftT x hx) _ (liftT y hy) (Nat.add_lt_add_right hl m)
  have hcard : T.card = R.card := by
    refine card_image_of_injOn ?_
    intro x hx y hy hh
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    dsimp at hh
    omega
  have hr : density X * (m:ℝ) ≤ T.card := by
    rw [hcard]
    rw [pow_succ,Nat.cast_mul,Nat.cast_ofNat] at hc
    change density X * ((m:ℝ)*2) ≤ _ at hc
    linarith
  exact ⟨⟨T,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ht,htf⟩,hr⟩⟩,m,le_rfl,liftT⟩

end Early.Differences
