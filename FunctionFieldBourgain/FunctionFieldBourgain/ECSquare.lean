import FunctionFieldBourgain.ECSecant

/-! # Kuo–Liu–Zhao Proposition 4.1, square case
Distinct residue classes solving the same nonsingular system modulo a
positive prime power have distinct reductions modulo the prime. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Finset MvPolynomial
open scoped Classical
variable {I J F : Type*} [Fintype I] [Fintype J] [Field F] [Fintype F]
    {w : Polynomial F} {l : ℕ}

theorem residue_bound {E R : Type*} [CommRing R] [Field E] [Fintype E] (φ : R →+* E)
    (G : I → MvPolynomial I R) (d : I → ℕ)
    (hd : ∀ i, 0 < d i) (hdeg : ∀ i, (G i).totalDegree ≤ d i)
    (a : I → R) (x : J → I → R)
    (hx : Function.Injective (fun b => φ ∘ x b))
    (hz : ∀ b i, φ (eval (x b) (G i) - a i) = 0)
    (hr : ∀ b, (Matrix.of fun i j => φ (eval (x b) (pderiv j (G i)))).det ≠ 0) :
    Fintype.card J ≤ ∏ i, d i := by
  let H (i) := MvPolynomial.map φ (G i - C (a i))
  have hH (i) : (H i).totalDegree ≤ d i := by
    apply le_trans (b:=(G i - C (a i)).totalDegree)
    · exact Finset.sup_mono (support_map_subset φ _)
    exact (totalDegree_sub _ _).trans (max_le (hdeg i) (by simp))
  refine field_bound H d hd hH _ hx ?_ ?_
  · intro b i
    unfold H
    rw [← map_eval,map_sub,eval_C]
    exact hz b i
  · intro b
    apply ne_of_eq_of_ne _ (hr b)
    congr 1
    ext i j
    change eval (φ ∘ x b) (pderiv j (MvPolynomial.map φ (G i - C (a i)))) =
      φ (eval (x b) (pderiv j (G i)))
    rw [pderiv_map,← map_eval]
    simp

theorem square_bound (hw : Irreducible w) (hl : 0 < l)
    (G : I → MvPolynomial I (Polynomial F)) (d : I → ℕ)
    (hd : ∀ i, 0 < d i) (hdeg : ∀ i, (G i).totalDegree ≤ d i)
    (a : I → Polynomial F) (x : J → I → Polynomial F)
    (hx : ∀ b c, (∀ i, w^l ∣ x b i - x c i) → b = c)
    (hz : ∀ b i, w^l ∣ eval (x b) (G i) - a i)
    (hr : ∀ b, (residueJac w G (x b)).det ≠ 0) :
    Fintype.card J ≤ ∏ i, d i := by
  let : Fact (Irreducible w) := ⟨hw⟩
  let : Fintype (AdjoinRoot w) :=
    Module.fintypeOfFintype (AdjoinRoot.powerBasis hw.ne_zero).basis
  refine residue_bound (AdjoinRoot.mk w) G d hd hdeg a x ?_ ?_ hr
  · intro b c he
    apply hx
    apply hensel hw (fun i => congrFun he i) _ (hr b)
    intro i
    simpa using dvd_sub (hz b i) (hz c i)
  intro b i
  exact AdjoinRoot.mk_eq_zero.mpr ((dvd_pow_self w hl.ne').trans (hz b i))

end FunctionFieldBourgain.EC
