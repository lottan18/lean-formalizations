import FunctionFieldBourgain.ECCount

/-! # The second partition and Jacobian step of Lemma 4.3 -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Finset MvPolynomial
open scoped Classical
variable {I J F : Type*} [Fintype I] [Fintype J] [Field F] [Fintype F]
    {w : Polynomial F} {l : ℕ}

theorem mixed_bound (hw : Irreducible w) (hl : 0 < l)
    (G : I → MvPolynomial I (Polynomial F)) (d : I → ℕ)
    (hd : ∀ i, 0 < d i) (hdeg : ∀ i, (G i).totalDegree ≤ d i)
    (m : I → ℕ) (hm : ∀ i, m i ≤ l) (x : J → I → Polynomial F)
    (hx : ∀ b c, (∀ i, w^l ∣ x b i - x c i) → b = c)
    (hz : ∀ b c i, w^(m i) ∣ eval (x b) (G i) - eval (x c) (G i))
    (hr : ∀ b, (residueJac w G (x b)).det ≠ 0) :
    Fintype.card J ≤ (∏ i, d i) * ((Fintype.card F)^w.natDegree)^(∑ i, (l-m i)) := by
  refine refine_system hw.ne_zero m hm (fun b i => eval (x b) (G i)) hz ?_
  intro S hS
  rcases S.eq_empty_or_nonempty with h|⟨t,ht⟩
  · simp [h]
  rw [← Fintype.card_coe]
  exact square_bound hw hl G d hd hdeg (fun i => eval (x t) (G i))
    (fun b : S => x b) (fun b c hh => Subtype.ext (hx b c hh))
    (fun b => hS b b.2 t ht) (fun b => hr b)

def signedSystem (σ : I → Polynomial F) (d : I → ℕ) (i : I) :
    MvPolynomial I (Polynomial F) := ∑ j, C (σ j) * X j ^ d i

def signedSum (σ x : I → Polynomial F) (k : ℕ) := ∑ j, σ j * x j ^ k

omit [Fintype F] in
theorem signed_eval (σ x : I → Polynomial F) (d : I → ℕ) (i : I) :
    eval x (signedSystem σ d i) = signedSum σ x (d i) := by
  simp [signedSystem,signedSum]

omit [Fintype F] in
theorem signed_degree (σ : I → Polynomial F) (d : I → ℕ) (i : I) :
    (signedSystem σ d i).totalDegree ≤ d i := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul _ _).trans ?_
  simp

end FunctionFieldBourgain.EC
