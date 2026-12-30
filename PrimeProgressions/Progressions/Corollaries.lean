import Progressions.Statements
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Filter.Finite
open Finset Filter Polynomial
noncomputable section
namespace Progressions

theorem fullFiber {α β : Type*} [DecidableEq β] (A : Finset α) (B : Finset β)
    (f : α → β) (hf : ∀ a ∈ A, f a ∈ B) (hb : B.Nonempty) :
    ∃ b ∈ B, (B.card:ℝ)⁻¹ * A.card ≤ ((A.filter fun a => f a = b).card:ℝ) := by
  have hB : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hb
  have h : B.card • ((B.card:ℝ)⁻¹ * A.card) ≤ ∑ _a ∈ A, (1:ℝ) := by
    rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hB.ne',one_mul]
    simp
  simpa using exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hf hb h

namespace Twins
variable {H : Finset ℕ} {m : ℕ} {ε : ℝ}

theorem ambient_nonempty (hc : Count H m ε) :
    ∀ᶠ N : ℕ in atTop, (ambient H m ε N).Nonempty := by
  obtain ⟨c,hc,h⟩ := hc
  filter_upwards [h,eventually_gt_atTop 1] with N hN hn
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hp : (0:ℝ) < (ambient H m ε N).card := lt_of_lt_of_le (by positivity) hN
  exact card_pos.mp (by exact_mod_cast hp)

def selected (H : Finset ℕ) (m : ℕ) (ε : ℝ) (S : Finset ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (ambient H m ε N).filter (fun n => ∀ h ∈ S, (n+h).Prime)

/-- A single collection of shifts has positive relative density for arbitrarily
large cutoffs. The selection is independent of the system of polynomials. -/
theorem fixed_shifts (hc : Count H m ε) :
    ∃ S ∈ H.powersetCard (m+1), ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ N : ℕ in atTop,
      δ * ((ambient H m ε N).card : ℝ) ≤ (selected H m ε S N).card := by
  classical
  let T := H.powersetCard (m+1)
  have pick (N n : ℕ) (hn : n ∈ ambient H m ε N) :
      ∃ S ∈ T, ∀ h ∈ S, (n+h).Prime := by
    obtain ⟨S,hs,hcard⟩ := exists_subset_card_eq (mem_filter.mp hn).2.2
    exact ⟨S,mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _),hcard⟩,
      fun h hh => (mem_filter.mp (hs hh)).2⟩
  have ht : T.Nonempty := by
    obtain ⟨N,n,hn⟩ := (ambient_nonempty hc).exists
    obtain ⟨S,hs,_⟩ := pick N n hn
    exact ⟨S,hs⟩
  have hall : ∃ᶠ N : ℕ in atTop, ∃ S ∈ T,
      (T.card:ℝ)⁻¹ * (ambient H m ε N).card ≤ (selected H m ε S N).card := by
    apply Eventually.frequently
    apply Eventually.of_forall
    intro N
    let f (n : ℕ) := if hn : n ∈ ambient H m ε N then (pick N n hn).choose else ∅
    have hf n (hn : n ∈ ambient H m ε N) :
        f n ∈ T ∧ ∀ h ∈ f n, (n+h).Prime := by
      simpa only [f,dif_pos hn] using (pick N n hn).choose_spec
    obtain ⟨S,hs,hS⟩ := fullFiber _ T f (fun n hn => (hf n hn).1) ht
    refine ⟨S,hs,hS.trans ?_⟩
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨ha,rfl⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨ha,(hf n ha).2⟩
  obtain ⟨S,hs,hS⟩ := (frequently_exists_finset T).mp hall
  exact ⟨S,hs,_,inv_pos.mpr (by exact_mod_cast card_pos.mpr ht),hS⟩

theorem corollary_1_1 (hc : Count H m ε) (hth : DenseConclusion H m ε) :
    ∃ S ⊆ H, S.card = m + 1 ∧ ShiftConclusion S := by
  obtain ⟨S,hs,δ,hd,h⟩ := fixed_shifts hc
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hs
  refine ⟨S,hs,he,?_⟩
  intro k P hp
  obtain ⟨N,hdn,ht⟩ := (h.and_eventually (hth k P hp δ hd)).exists
  obtain ⟨x,y,hx,hy,hw⟩ := ht _ (filter_subset _ _) hdn
  refine ⟨x,y,hx,hy,?_⟩
  intro a ha j
  obtain ⟨z,hz,hz'⟩ := hw j
  refine ⟨z+a,(mem_filter.mp hz).2 a ha,?_⟩
  rw [Nat.cast_add,hz']
  ring

def PolymathInput : Prop :=
  ∃ H : Finset ℕ, H.card = 50 ∧ Admissible H ∧
    (∀ a ∈ H, ∀ b ∈ H, b ≤ a + 246) ∧ ∃ ε : ℝ, 0 < ε ∧ Count H 1 ε

theorem corollary_1_2 (hp : PolymathInput) (hth : twinTheorem) :
    GapConclusion := by
  obtain ⟨H,_,ha,hd,ε,he,hc⟩ := hp
  obtain ⟨S,hs,hcard,h⟩ := corollary_1_1 hc (hth H 1 ε ha he hc)
  have pair : ∃ a b : ℕ, a < b ∧ S = {a,b} := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
    rcases lt_or_gt_of_ne hab with hl | hl
    · exact ⟨a,b,hl,rfl⟩
    · exact ⟨b,a,hl,by rw [pair_comm]⟩
  obtain ⟨a,b,hab,rfl⟩ := pair
  have ha' : a ∈ ({a,b}:Finset ℕ) := by simp
  have hb' : b ∈ ({a,b}:Finset ℕ) := by simp
  have hbound := hd a (hs ha') b (hs hb')
  refine ⟨b-a,by omega,by omega,?_⟩
  intro k P hP
  obtain ⟨x,y,hx,hy,hxy⟩ := h k P hP
  refine ⟨x+a,y,by omega,hy,fun j => ?_⟩
  rw [Nat.cast_add,Nat.cast_sub hab.le]
  refine ⟨hxy a ha' j,?_⟩
  convert hxy b hb' j using 1
  ring

end Twins
end Progressions
