import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Agrawal, Bhatia, Gupta, Lamb, Lott, Rice and Ward, arXiv:2208.09720v3.
A finite system stores pairs [r,m] with 0 ≤ r < m. Computations use
natural representatives. Proposition 2.1 connects these tests to all
integers, including negative representatives. -/
open Finset
namespace Early.Cover

abbrev Class := ℕ × ℕ
abbrev System := Finset Class

def Valid (S : System) := ∀ c ∈ S, 2 ≤ c.2 ∧ c.1 < c.2
def Distinct (S : System) := Set.InjOn Prod.snd (S : Set Class)
def Meets (x : ℕ) (c : Class) := x % c.2 = c.1
def Covered (S : System) (x : ℕ) := ∃ c ∈ S, Meets x c
def Covers (S : System) := ∀ x, Covered S x
def CoversInt (S : System) := ∀ x : ℤ, ∃ c ∈ S, x ≡ (c.1:ℤ) [ZMOD (c.2:ℤ)]
def Irredundant (S : System) := ∀ c ∈ S, ¬ Covers (S.erase c)
def Member (k : ℕ) (S : System) := Valid S ∧ Distinct S ∧ S.card = k ∧ Covers S ∧ Irredundant S

def period (S : System) := S.lcm Prod.snd

variable {S T : System} {x y M : ℕ} {c : Class}

theorem Valid.mono (h : Valid S) (ht : T ⊆ S) : Valid T := fun c hc => h c (ht hc)
theorem Distinct.mono (h : Distinct S) (ht : T ⊆ S) : Distinct T := Set.InjOn.mono ht h

theorem Valid.period_pos (h : Valid S) : 0 < period S := by
  rw [Nat.pos_iff_ne_zero,period,Finset.lcm_ne_zero_iff]
  exact fun c hc => by have := (h c hc).1; omega

theorem divides_period (hc : c ∈ S) : c.2 ∣ period S := dvd_lcm hc

theorem Covered.mono (h : Covered S x) (ht : S ⊆ T) : Covered T x := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,ht hc,he⟩

theorem Meets.modEq (h : Meets x c) (hy : y ≡ x [MOD c.2]) : Meets y c := Eq.trans hy h

theorem Covered.periodic (h : Covered S x) (he : y ≡ x [MOD period S]) :
    Covered S y := by
  obtain ⟨c,hc,hu⟩ := h
  exact ⟨c,hc,hu.modEq (he.of_dvd (divides_period hc))⟩

theorem finite_test (hm : 0 < M) (hs : ∀ c ∈ S, c.2 ∣ M) :
    Covers S ↔ ∀ x ∈ range M, Covered S x := by
  refine ⟨fun h x _ => h x,fun h x => ?_⟩
  have he : x ≡ x % M [MOD M] := by simp [Nat.ModEq]
  exact (h _ (mem_range.mpr (Nat.mod_lt x hm))).periodic (he.of_dvd (lcm_dvd hs))

theorem proposition_2_1 (h : Valid S) :
    CoversInt S ↔ ∀ x ∈ range (period S), Covered S x := by
  constructor
  · intro hc x hx
    obtain ⟨c,hc,he⟩ := hc x
    have hu : x ≡ c.1 [MOD c.2] := by exact_mod_cast he
    exact ⟨c,hc,Eq.trans hu (Nat.mod_eq_of_lt (h c hc).2)⟩
  · intro hc x
    have hp := h.period_pos
    have hx : 0 ≤ x % period S := Int.emod_nonneg _ (by positivity)
    have hy : x % period S < (period S:ℤ) := Int.emod_lt_of_pos x (by positivity)
    obtain ⟨c,hs,hu⟩ := hc (x%period S).toNat (mem_range.mpr (by omega))
    have he : (x%period S).toNat ≡ c.1 [MOD c.2] :=
      hu.trans (Nat.mod_eq_of_lt (h c hs).2).symm
    have hv : ((x%period S).toNat:ℤ) ≡ c.1 [ZMOD (c.2:ℤ)] := by exact_mod_cast he
    rw [Int.toNat_of_nonneg hx] at hv
    have ht : x ≡ x%period S [ZMOD (period S:ℤ)] := by simp [Int.ModEq]
    exact ⟨c,hs,(ht.of_dvd (Nat.cast_dvd_cast (divides_period hs))).trans hv⟩

theorem Valid.covers_iff (h : Valid S) : Covers S ↔ CoversInt S :=
  (finite_test h.period_pos (fun _ hc => divides_period hc)).trans (proposition_2_1 h).symm

theorem minimal_subsystem (h : Covers S) : ∃ T ⊆ S, Covers T ∧ Irredundant T := by
  classical
  let F := S.powerset.filter Covers
  have hF : F.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image F card hF
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  have hh := mem_powerset.mp ht
  refine ⟨T,hh,hc,fun c hct he => ?_⟩
  exact (card_erase_lt_of_mem hct).not_ge (hmin _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset c T).trans hh),he⟩))

end Early.Cover
