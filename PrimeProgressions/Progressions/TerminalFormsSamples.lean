import Progressions.TerminalFormsSize

/-! Passage from interval samples indexed by all the variables to the
ordered averages used for a PET row, a terminal moment or a face. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
open scoped Classical
noncomputable section
namespace Progressions.Terminal.Forms
open PET Reference Progressions.Dual GCS

variable {α : Type} {d N B H M n s j J K D V L U : ℕ}

def side (B M H : ℕ) : AllVars n s j → ℕ :=
  Sum.elim (fun _ => H) (Sum.elim (fun _ => M) (fun _ => B))

def samples (B M H n s j : ℕ) :
    (T s B × Params n H × (Fin j → Fin M)) ≃
      ((i : AllVars n s j) → Fin (side B M H i)) where
  toFun p
    | .inl i => p.2.1 i
    | .inr (.inl i) => p.2.2 i
    | .inr (.inr (γ,b)) => p.1 γ b
  invFun f := (fun γ b => f (.inr (.inr (γ,b))),fun i => f (.inl i),
    fun i => f (.inr (.inl i)))
  left_inv _ := rfl
  right_inv _ := by funext i; rcases i with i | i|⟨γ,b⟩ <;> rfl

theorem samples_draw (z : T s B) (h : Params n H) (y : Fin j → Fin M) :
    Rect.sample (side B M H) (samples B M H n s j (z,h,y)) = draw h z y := by
  funext i
  rcases i with i | i|⟨γ,b⟩ <;> rfl

variable [NeZero N] [Fintype α] {ρ : Box d N → ℝ} {δ : ℝ}

theorem rect_eq (B M H : ℕ) (q : α → Fin d → Full n s j) (ρ : Box d N → ℝ) :
    Progressions.Forms.subproduct (Rect.shift N (side B M H) q) ρ univ =
      rectAverage B M H q ρ := by
  unfold Progressions.Forms.subproduct
  rw [← average_equiv (samples B M H n s j),av_prod]
  refine congrArg average (funext fun z => ?_)
  rw [av_prod]
  unfold Rect.shift evalVec
  simp_rw [samples_draw]

theorem rect_small (hr : Rect.Condition J K D V L U ρ δ)
    (hb : L ≤ B ∧ B ≤ U) (hm : L ≤ M ∧ M ≤ U) (hh : L ≤ H ∧ H ≤ U)
    (hj : Fintype.card (AllVars n s j) ≤ J) (hk : Fintype.card α ≤ K)
    {q : α → Fin d → Full n s j} (hq : Rect.Good D V q) :
    |rectAverage B M H q ρ - 1| ≤ δ := by
  rw [← rect_eq]
  apply hr hj hk (side B M H) _ q hq
  rintro (i|i|i)
  · exact hh
  · exact hm
  · exact hb

end Progressions.Terminal.Forms
