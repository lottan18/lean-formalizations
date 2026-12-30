import Progressions.Origin
import Progressions.TerminalBound

/-! A weight that is no longer active can never become a linear
neighbour of the distinguished vertex. In particular the two copies
of the inner average in the second moment have different y variables. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Progressions.PET

variable {ι : Type} {d n l k W : ℕ} {i : Fin d} {s t : Finset ι}
  {p : ι → Y d} {r a : ι}

/-- The active set s, together with the entire retained set t. -/
structure Tracks (i : Fin d) (s t : Finset ι) (p : ι → Y d) (r : ι) : Prop where
  subset : s ⊆ t
  unique : UniqueAt t p
  based : Based p
  near : ∀ x ∈ t, (projected p i x r).natDegree ≤ 1 → x ∈ s

theorem tracks_start (i : Fin d) (P : Family d k) (hz : Vanishes P) (hg : generalPosition P)
    (hi : Function.Injective P) (hw : 0 < W) (r : Fin k) :
    Tracks i univ univ (initial P W) r :=
  ⟨Subset.refl _,unique_start P hz hg hi hw,based_start P W,fun _ hx _ => hx⟩

theorem Tracks.step (h : Tracks i s t p r) (hp : System n p)
    (hn : 1 < (projected p i a r).natDegree) :
    Tracks i (live s (projected p i a)) (keep t (projected p i a))
      (double n p a id) (r,false) := by
  refine ⟨live_subset _ h.subset,h.unique.step hp a i,h.based.step n a,?_⟩
  intro x hx he
  have hh := PET.near hp hn x he
  exact mem_product.mpr ⟨mem_filter.mpr ⟨h.near _ ((mem_keep _ x).mp hx).1 hh.1,
    zero_lt_one.trans hh.2⟩,mem_univ _⟩

theorem Tracks.nonlinear (h : Tracks i s t p r) (hp : System n p)
    {x : ι} (hx : x ∈ t) (ha : x ∉ s) (j : Fin d) :
    1 < (projected p j r x).natDegree := by
  by_contra! hn
  apply ha
  apply h.near x hx
  rw [projected,reverse_deg,(hp x r).common i j]
  exact hn

/-- The data used to index the three families in (3.32)–(3.34). -/
structure TerminalData (s t : Finset ι) (p : ι → Y d) (r : ι) : Prop where
  root : r ∈ s
  subset : s ⊆ t
  unique : UniqueAt t p
  based : Based p
  linear : ∀ x ∈ s, ∀ j, (projected p j r x).natDegree ≤ 1
  nonlinear : ∀ x ∈ t, x ∉ s → ∀ j, 1 < (projected p j r x).natDegree
  slopes : DistinctSlopes s p r

theorem Tracks.finish (h : Tracks i s t p r) (hc : Checked i n s p r 0) :
    TerminalData s t p r := by
  cases hc with
  | finish hr hp _ hd hl _ _ =>
    exact ⟨hr,h.subset,h.unique,h.based,hl,fun _ => h.nonlinear hp,hd⟩

end Progressions.PET
