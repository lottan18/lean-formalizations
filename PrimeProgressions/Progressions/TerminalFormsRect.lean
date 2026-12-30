import Progressions.Expansion
import Progressions.Directions

/-! A polynomial forms test over independent intervals of arbitrary lengths.
The number of samples and the number of forms have separate bounds. -/
open Finset MvPolynomial PrimeLattice.IndependentBases
open scoped Classical
noncomputable section
namespace Progressions.Rect

variable {α σ τ : Type} {d N D E V W J K L U : ℕ}
  {p q : MvPolynomial σ ℤ}

structure Bound (D V : ℕ) (p : MvPolynomial σ ℤ) : Prop where
  degree : p.totalDegree ≤ D
  coeff : ∀ m, |MvPolynomial.coeff m p| ≤ (V:ℤ)

theorem Bound.mono (h : Bound D V p) (hd : D ≤ E) (hv : V ≤ W) : Bound E W p :=
  ⟨h.degree.trans hd,fun m => (h.coeff m).trans (by exact_mod_cast hv)⟩

theorem Bound.zero (D V : ℕ) : Bound D V (0 : MvPolynomial σ ℤ) :=
  ⟨by simp,fun _ => by simp⟩

theorem Bound.C {a : ℤ} (ha : |a| ≤ (V:ℤ)) :
    Bound D V (MvPolynomial.C a : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _,fun m => ?_⟩
  rw [coeff_C]
  split
  · exact ha
  simp

theorem Bound.add (hp : Bound D V p) (hq : Bound D W q) : Bound D (V+W) (p+q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le hp.degree hq.degree),fun m => ?_⟩
  rw [coeff_add,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hp.coeff m) (hq.coeff m))

theorem Bound.sub (hp : Bound D V p) (hq : Bound D W q) : Bound D (V+W) (p-q) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hp.degree hq.degree),fun m => ?_⟩
  rw [coeff_sub,Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (hp.coeff m) (hq.coeff m))

theorem Bound.mul_X (hp : Bound D V p) (i : σ) : Bound (D+1) V (p*X i) := by
  refine ⟨(totalDegree_mul _ _).trans (add_le_add hp.degree (by simp)),fun m => ?_⟩
  rw [mul_comm,coeff_X_mul']
  split
  · exact hp.coeff _
  simp

theorem Bound.sum {f : α → MvPolynomial σ ℤ} {s : Finset α}
    (h : ∀ i ∈ s, Bound D V (f i)) : Bound D (s.card*V) (∑ i ∈ s, f i) := by
  refine ⟨totalDegree_finsetSum_le (fun i hi => (h i hi).degree),fun m => ?_⟩
  rw [coeff_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun i hi => (h i hi).coeff m)).trans ?_
  simp

theorem Bound.rename (h : Bound D V p) {f : σ → τ} (hf : Function.Injective f) :
    Bound D V (MvPolynomial.rename f p) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.degree,fun m => ?_⟩
  by_cases hz : (MvPolynomial.rename f p).coeff m = 0
  · rw [hz,abs_zero]; positivity
  obtain ⟨l,rfl,_⟩ := coeff_rename_ne_zero f p m hz
  rw [coeff_rename_mapDomain _ hf]
  exact h.coeff _

structure Good (D V : ℕ) (q : α → Fin d → MvPolynomial σ ℤ) : Prop where
  bound : ∀ a i, Bound D V (q a i)
  varies : ∀ ⦃a b⦄, a ≠ b → ∀ i (c : ℤ), q a i - q b i ≠ C c

def sample (m : σ → ℕ) (z : ∀ i, Fin (m i)) (i : σ) : ℤ := (z i).val + (1:ℤ)

def shift (N : ℕ) (m : σ → ℕ) (q : α → Fin d → MvPolynomial σ ℤ)
    (z : ∀ i, Fin (m i)) (a : α) : Box d N :=
  fun i => (MvPolynomial.eval (sample m z) (q a i) : ℤ)

variable [NeZero N]

def Condition (J K D V L U : ℕ) (ρ : Box d N → ℝ) (δ : ℝ) : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] [DecidableEq σ],
    Fintype.card σ ≤ J → Fintype.card α ≤ K →
    ∀ m : σ → ℕ, (∀ i, L ≤ m i ∧ m i ≤ U) →
    ∀ q : α → Fin d → MvPolynomial σ ℤ, Good D V q →
      Forms.Uniform (shift N m q) ρ δ

end Progressions.Rect
