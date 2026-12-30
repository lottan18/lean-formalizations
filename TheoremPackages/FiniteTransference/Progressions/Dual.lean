import Progressions.Gowers
import Progressions.DenseModel

/-! The dual test at a vertex v always takes the difference of each shift
from the shift at v. This is the translation that gives identity (4.2). -/
open PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open Finset
noncomputable section
namespace Progressions
open GCS Model
namespace Dual

variable {d N s M : ℕ} [NeZero N] {A : Type} [Fintype A]
abbrev V (s : ℕ) := Bits (Fin s)
abbrev T (s M : ℕ) := Samples (Fin s) (Fin M)
def root (s : ℕ) : V s := fun _ => false

def offset (q : Fin s → Box d N) (y : Fin s → Fin M) : Box d N :=
  ∑ i, ((y i).val + 1) • q i

def shifts (M : ℕ) (q : A → Fin s → Box d N) (a : A) (t : T s M) (v : V s) :=
  offset (q a) (val t v)

def allShifts (M : ℕ) (q : A → Fin s → Box d N) (t : A × T s M) := shifts M q t.1 t.2

omit [Fintype A] in
theorem cross_gcs (M : ℕ) (q : A → Fin s → Box d N) (a b : A)
    (F : V s × V s → Box d N → ℝ) :
    |cubeForm (crossShift (shifts M q a) (shifts M q b)) F| ≤
      ∏ u, cubeNorm (crossShift (shifts M q a) (shifts M q b)) (F u) := by
  let D (t : Fin s ⊕ Fin s → Fin M) :=
    offset (q a) (fun i => t (.inl i)) + offset (q b) (fun i => t (.inr i))
  exact gcs_equiv D (Equiv.sumArrowEquivProdArrow _ _ Bool)
    (Equiv.sumArrowEquivProdArrow _ _ (Bool → Fin M)) _ (fun _ _ => rfl) F

theorem mass_eq_average (f : Box d N → ℝ) : mass f = average f := by
  simp only [mass,average,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]

def tests (M : ℕ) (q : A → Fin s → Box d N) : Set (Box d N → ℝ) :=
  {u | ∃ F : V s → Box d N → ℝ, (∀ v, v ≠ root s → ∀ x, |F v x| ≤ 1) ∧
    u = rerootedDual (allShifts M q) (root s) F}

variable [Nonempty A] [NeZero M]

omit [NeZero N] in
theorem tests_one (q : A → Fin s → Box d N) : (fun _ => 1) ∈ tests M q := by
  refine ⟨fun _ _ => 1,fun _ _ _ => by simp,?_⟩
  ext x
  simp [rerootedDual,average_const]

omit [NeZero N] in
theorem tests_bound (q : A → Fin s → Box d N) : ∀ u ∈ tests M q, ∀ x, |u x| ≤ 1 := by
  rintro _ ⟨F,hf,rfl⟩ x
  have h := rerootedDual_abs_le (allShifts M q) (root s) F (fun _ _ => 1) hf x
  simpa [rerootedDual,average_const] using h

omit [Nonempty A] [NeZero M] in
theorem base {f g : Box d N → ℝ} {q : A → Fin s → Box d N} {β : ℝ}
    (h : ∀ u ∈ tests M q, |corr f g u| ≤ β)
    (nu : Box d N → ℝ) (F : V s → Box d N → ℝ)
    (hf : MaskedTuple (root s) nu (fun x => f x - g x) ∅ F) :
    |cubeForm (allShifts M q) F| ≤ β := by
  have he := h _ ⟨F,fun v hv x => by simpa using hf.2 v hv x,rfl⟩
  unfold corr at he
  rw [mass_eq_average] at he
  rw [← pairing_rerooted_eq_cube _ (root s),hf.1]
  exact he

theorem mass_close {f g : Box d N → ℝ} {q : A → Fin s → Box d N} {β : ℝ}
    (h : ∀ u ∈ tests M q, |corr f g u| ≤ β) : |mass f - mass g| ≤ β := by
  have he := h _ (tests_one q)
  simpa only [corr,mul_one,mass_sub] using he

end Dual
end Progressions
