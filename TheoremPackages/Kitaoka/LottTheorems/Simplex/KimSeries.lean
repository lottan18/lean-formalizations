import LottTheorems.Simplex.KimHeight

/-! Kim §5. Sum over the actual countable family of primitive flags.
The indicator identity uses extended cardinals, so finiteness and
integrability are not prerequisites for unfolding. -/
open MeasureTheory Set Module SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped ENNReal
noncomputable section
namespace LottTheorems.Simplex
variable {n r b : ℕ}

abbrev KimFlags (n r b : ℕ) :=
  {F : PrimitiveFlag n // finrank ℤ F.lower = r ∧ finrank ℤ F.upper = b}

theorem kimFlags_ext {F G : KimFlags n r b} (hl : F.val.lower = G.val.lower)
    (hu : F.val.upper = G.val.upper) : F = G := by
  rcases F with ⟨⟨_,_,_,_,_⟩,_⟩
  rcases G with ⟨⟨_,_,_,_,_⟩,_⟩
  simp only at hl hu
  subst_vars
  rfl

instance countableKimFlags : Countable (KimFlags n r b) := by
  have : Countable (Submodule ℤ (Fin n → ℤ)) := by
    let f (s : Finset (Fin n → ℤ)) := Submodule.span ℤ (s : Set (Fin n → ℤ))
    have hf : Function.Surjective f := fun L => IsNoetherian.noetherian L
    exact hf.countable
  let pair := fun F : KimFlags n r b => (F.val.lower,F.val.upper)
  have hi : Function.Injective pair := fun _ _ h =>
    kimFlags_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact hi.countable

def kimWindow (F : KimFlags n r b) (H₁ H₂ : ℝ) : Set (RealSL n) :=
  {x | kimHeight F.val.lower x ≤ H₁ ∧ kimHeight F.val.upper x ≤ H₂}

theorem measurable_kimWindow (F : KimFlags n r b) (H₁ H₂ : ℝ) :
    MeasurableSet (kimWindow F H₁ H₂) :=
  (measurableSet_le (continuous_kimHeight _).measurable measurable_const).inter
    (measurableSet_le (continuous_kimHeight _).measurable measurable_const)

theorem kim_count_eq_tsum (x : RealSL n) (r b : ℕ) (H₁ H₂ : ℝ) :
    transportedFlagCount (inverseFrame x).toContinuousLinearMap r b H₁ H₂ =
    ∑' F : KimFlags n r b, (kimWindow F H₁ H₂).indicator (fun _ => (1:ℝ≥0∞)) x := by
  classical
  let S : Set (KimFlags n r b) := {F | x ∈ kimWindow F H₁ H₂}
  let e : TransportedBoundedFlags (inverseFrame x).toContinuousLinearMap r b H₁ H₂ ≃ S :=
    { toFun := fun F => ⟨⟨F.val,F.property.1,F.property.2.1⟩, F.property.2.2⟩
      invFun := fun F => ⟨F.val.val,F.val.property.1,F.val.property.2,F.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [transportedFlagCount, ENat.card_congr e, ← ENNReal.tsum_one]
  rw [tsum_subtype S (fun _ => (1:ℝ≥0∞))]
  apply tsum_congr
  intro F
  by_cases h : x ∈ kimWindow F H₁ H₂
  · rw [indicator_of_mem (show F ∈ S from h), indicator_of_mem h]
  · rw [indicator_of_notMem (show F ∉ S from h), indicator_of_notMem h]

theorem measurable_kimCount (n r b : ℕ) (H₁ H₂ : ℝ) :
    Measurable (fun x : RealSL n =>
      transportedFlagCount (inverseFrame x).toContinuousLinearMap r b H₁ H₂) := by
  simp only [kim_count_eq_tsum]
  exact Measurable.tsum (fun F =>
    measurable_const.indicator (measurable_kimWindow F _ _))

theorem kim_lintegral_tsum (D : Set (RealSL n)) (r b : ℕ) (H₁ H₂ : ℝ) :
    (∫⁻ x in D, transportedFlagCount (inverseFrame x).toContinuousLinearMap r b H₁ H₂
      ∂haarMeasure n) =
    ∑' F : KimFlags n r b, haarMeasure n (kimWindow F H₁ H₂ ∩ D) := by
  simp only [kim_count_eq_tsum]
  rw [lintegral_tsum (fun F => (measurable_const.indicator
    (measurable_kimWindow F H₁ H₂)).aemeasurable)]
  apply tsum_congr
  intro F
  rw [setLIntegral_indicator (measurable_kimWindow _ _ _), setLIntegral_one]
end LottTheorems.Simplex
end
