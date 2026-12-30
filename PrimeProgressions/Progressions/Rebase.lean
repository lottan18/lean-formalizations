import Progressions.Endpoints
import Progressions.Dual
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Terminal
open Progressions.Dual GCS
variable {d N s M B : ℕ} [NeZero N] {A : Type} [Fintype A]
variable (q c : A → Fin s → Box d N) (f : Box d N → ℝ)
  (g : Fin s → Box d N → ℝ) (U : A → ℤ → Box d N → ℝ)

/-- The summation variable is an integer, without cyclic wraparound. -/
def raw (y : ℤ) :=
  average fun a => average fun x => f x * U a y x *
    ∏ i, g i (x + y • q a i + c a i)

def lengthSum (t : Fin s → Fin B) := ∑ j, ((t j).val + 1)

theorem short_sum (t : Fin s → Fin B) : lengthSum t ≤ s*B := by
  unfold lengthSum
  simpa using sum_le_sum (s:=univ) (fun i _ => (show (t i).val+1 ≤ B from (t i).isLt))

def rootAt (B : ℕ) (p : A × Box d N) (t : Fin s → Fin B) :=
  f (p.2 + offset (q p.1) t)

def yAt (y : Fin M) (t : Fin s → Fin B) : ℤ :=
  (y.val:ℤ) + 1 - lengthSum t

def position (B M : ℕ) (i : Fin s) (p : (A × Box d N) × Fin M) (t : Fin s → Fin B) :=
  p.1.2 + offset (q p.1.1) t + yAt p.2 t • q p.1.1 i + c p.1.1 i

def activeAt (B M : ℕ) (i : Fin s) (p : (A × Box d N) × Fin M) (t : Fin s → Fin B) :=
  g i (position q c B M i p t)

def restAt (B M : ℕ) (p : (A × Box d N) × Fin M) (t : Fin s → Fin B) :=
  U p.1.1 (yAt p.2 t) (p.1.2 + offset (q p.1.1) t)

theorem cancel (a : A) (i : Fin s) (y : Fin M) (t : Fin s → Fin B) :
    offset (q a) t + yAt y t • q a i =
    ((y.val:ℤ)+1) • q a i + ∑ j ∈ univ.erase i, ((t j).val+1) • (q a j - q a i) := by
  unfold offset yAt lengthSum
  simp only [sub_smul,natCast_zsmul,sum_smul,smul_sub,sum_sub_distrib]
  rw [← add_sum_erase univ (fun j => ((t j).val+1) • q a j) (mem_univ i),
    ← add_sum_erase univ (fun j => ((t j).val+1) • q a i) (mem_univ i)]
  abel

theorem active_missing : Missing (activeAt q c g B M) := by
  intro i p t t' h
  have he : (∑ j ∈ univ.erase i, ((t j).val+1) • (q p.1.1 j - q p.1.1 i)) =
      ∑ j ∈ univ.erase i, ((t' j).val+1) • (q p.1.1 j - q p.1.1 i) :=
    sum_congr rfl (fun j hj => by rw [h j (mem_erase.mp hj).1])
  simp only [activeAt,position,add_assoc p.1.2 (offset _ _),cancel,he]

def moved (B M : ℕ) :=
  count (core (rootAt q f B) (restAt q U B M)) (activeAt q c g B M)

theorem window_eq (f : ℤ → ℝ) :
    window M f = average (fun y : Fin M => f ((y.val:ℤ)+1)) := by
  rw [average,Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun j => f ((j:ℤ)+1))]
  rfl

theorem moved_eq :
    moved q c f g U B M = average (fun t : Fin s → Fin B =>
      window M (fun y => raw q c f g U (y-lengthSum t))) := by
  unfold moved count
  rw [average_comm]
  congr 1
  funext t
  rw [window_eq,av_prod,average_comm]
  congr 1
  funext y
  rw [av_prod]
  unfold raw
  congr 1
  funext a
  symm
  rw [← average_equiv (Equiv.addRight (offset (q a) t))]
  rfl

/-- The actual interval cost of the rebase in (3.26). -/
theorem shift_cost [NeZero B] {C : ℝ} (hC : 0 ≤ C) (h : ∀ y, |raw q c f g U y| ≤ C) :
    |window M (raw q c f g U) - moved q c f g U B M| ≤ 2*(s*B:ℕ)*C/M := by
  rw [moved_eq]
  exact sample_shift _ short_sum _ hC h

end Progressions.Terminal
