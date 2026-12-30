import Progressions.Directions
noncomputable section
namespace Progressions.Reference
open PET
variable {m s d k W V : ℕ} {P : Family d k}

/-- A record of pivot choices. One can skip parameters in order to
put the slopes for different distinguished nodes on disjoint blocks. -/
inductive History (P : Family d k) (W : ℕ) : ℕ → {ι : Type} → (ι → Y d) → Prop
  | start : History P W 0 (initial P W)
  | extend {n r : ℕ} {ι : Type} {p : ι → Y d} :
      History P W n p → n ≤ r → History P W r p
  | step {n : ℕ} {ι κ : Type} {p : ι → Y d} :
      History P W n p → (a : ι) → (f : κ → ι × Bool) →
        History P W (n+2) (double n p a f)

theorem History.invariant {ι : Type} {p : ι → Y d}
    (h : History P W m p) (hp : generalPosition P) (hw : 0 < W) : System m p := by
  induction h with
  | start => exact PET.start P hp hw
  | extend _ hr ih =>
    intro i j l hl a u hu
    obtain ⟨hn,hc⟩ := ih i j l hl a u hu
    exact ⟨fun x hx => ⟨(hn x hx).1.trans_le hr,(hn x hx).2⟩,hc⟩
  | step _ a f ih => exact ih.double_step a f

def Produced (P : Family d k) (W m : ℕ) (Q : Slopes s d) : Prop :=
  ∀ j, (Q j = fun _ => 1) ∨ ∃ (ι : Type) (p : ι → Y d) (a b : ι), History P W m p ∧
    (∀ i, ((p a - p b) i).natDegree ≤ 1) ∧
    Q j = fun i => ((p a - p b) i).coeff 1

theorem Produced.eligible {Q : Slopes s d} (h : Produced P W m Q)
    (hp : generalPosition P) (hw : 0 < W)
    (hne : ∀ j, ∃ i, Q j i ≠ 0)
    (hs : ∀ j i u, |MvPolynomial.coeff u (Q j i)| ≤ (V:ℤ)) :
    Eligible m V Q := by
  refine ⟨?_,hne,hs⟩
  intro j
  rcases h j with he | ⟨ι,p,a,b,hh,hl,he⟩
  · rw [he]
    intro i u hu
    simp [MvPolynomial.coeff_one] at hu
    subst u
    simp [SquarefreeBelow,MvPolynomial.coeff_one]
  rw [he]
  exact (hh.invariant hp hw).terminal a b hl

end Progressions.Reference
