import Progressions.Reflection
import Progressions.Earlier.CoherentDensification

/-! Gowers–Cauchy–Schwarz for arbitrary finite local box directions.
Reflect each coordinate in turn, pairing every label v with its bit flip. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
noncomputable section
namespace Progressions.GCS
variable {I J G : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype G] [AddCommGroup G]

def layer (D : (I → J) → G) (F : Bits I → G → ℝ) (S : Finset I) (v : Bits I) :=
  |cube D (fun u => F (mix S v u))|

theorem reflect_layer (D : (I → J) → G) (F : Bits I → G → ℝ)
    (S : Finset I) (i : I) (hi : i ∉ S) (v : Bits I) :
    layer D F S v ^ 2 ≤ layer D F (insert i S) v * layer D F (insert i S) (flip i v) := by
  let A := fun u => F (mix S v u)
  have hs (b : Bool) : |cube D A|^2 ≤
      |cube D (overwrite i b A)| * |cube D (overwrite i (!b) A)| := by
    cases b
    · exact reflection i D A
    · rw [mul_comm]
      exact reflection i D A
  have h₁ : overwrite i (v i) A = fun u => F (mix (insert i S) v u) :=
    funext fun u => congrArg F (mix_eq S i hi v u).1
  have h₂ : overwrite i (!v i) A = fun u => F (mix (insert i S) (flip i v) u) :=
    funext fun u => congrArg F (mix_eq S i hi v u).2
  simpa only [h₁,h₂,layer,A] using hs (v i)

theorem iterate (D : (I → J) → G) (F : Bits I → G → ℝ) (S : Finset I) :
    |cube D F| ^ Fintype.card (Bits I) ≤ ∏ v, layer D F S v := by
  induction S using Finset.induction_on with
  | empty =>
    have he (v u : Bits I) : mix ∅ v u = u := by ext j; simp [mix]
    simp [layer,he]
  | @insert i S hi ih =>
    apply ih.trans
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (prod_nonneg (fun _ _ => abs_nonneg _))
    rw [← prod_pow]
    apply (prod_le_prod (fun _ _ => sq_nonneg _)
      (fun v _ => reflect_layer D F S i hi v)).trans_eq
    rw [prod_mul_distrib,Equiv.prod_comp (flip i) (layer D F (insert i S)),sq]

theorem gcs (D : (I → J) → G) (F : Bits I → G → ℝ) :
    |cube D F| ^ Fintype.card (Bits I) ≤ ∏ v, |cube D (fun _ => F v)| := by
  have he (v u : Bits I) : mix univ v u = v := by ext j; simp [mix]
  simpa [layer,he] using iterate D F univ

variable {V T : Type*} [Fintype V] [Fintype T]

theorem transport (D : (I → J) → G) (e : Bits I ≃ V) (u : Samples I J ≃ T)
    (s : T → V → G) (hs : ∀ t v, s (u t) (e v) = D (val t v)) (F : V → G → ℝ) :
    cubeForm s F = cube D (fun v => F (e v)) := by
  unfold cubeForm cube
  rw [← average_equiv u]
  congr 1
  funext t
  congr 1
  funext x
  rw [← Equiv.prod_comp e (fun v => F v (x + s (u t) v))]
  simp only [hs]

theorem gcs_equiv [Nonempty V] (D : (I → J) → G) (e : Bits I ≃ V)
    (u : Samples I J ≃ T) (s : T → V → G)
    (hs : ∀ t v, s (u t) (e v) = D (val t v)) (F : V → G → ℝ) :
    |cubeForm s F| ≤ ∏ v, cubeNorm s (F v) := by
  apply le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α:=V))
    (prod_nonneg (fun _ _ => cubeNorm_nonneg _ _))
  rw [← prod_pow]
  simp only [cubeNorm_pow_card,transport D e u s hs]
  rw [← Fintype.card_congr e,← Equiv.prod_comp e
    (fun v => |cube D (fun _ => F v)|)]
  exact gcs D _

end Progressions.GCS
