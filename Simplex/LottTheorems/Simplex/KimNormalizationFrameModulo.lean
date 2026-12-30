import LottTheorems.Simplex.KimNormalizationFrameLimit

/-! # A uniform majorant for normalized lattice counts

In each residue class met by the ball choose a representative.
Subtract it and divide by R. The residue class and the vector
in the ball of radius two recover the original vector. -/

noncomputable section
open MeasureTheory Module Set Filter SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped Pointwise ENNReal Topology
namespace LottTheorems.Simplex.Kim
variable {n : ℕ}

theorem shortVectors_modulo (x : RealSL n) {R : ℕ} (hR : 0 < R) :
    Nat.card (shortVectors x R) ≤ R^n * Nat.card (shortVectors x 2) := by
  classical
  have : NeZero R := ⟨hR.ne'⟩
  let res : shortVectors x R → Fin n → ZMod R := fun z i => z.val i
  let cls : shortVectors x R → Set.range res := fun z => ⟨res z,z,rfl⟩
  let rep : Set.range res → shortVectors x R := fun a => a.property.choose
  have hr (a : Set.range res) : res (rep a) = a.val := a.property.choose_spec
  have hdiff (z : shortVectors x R) :
      ∃ v : Fin n → ℤ, (R:ℤ) • v = z.val - (rep (cls z)).val := by
    have hd (i : Fin n) : (R:ℤ) ∣ z.val i - (rep (cls z)).val i :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ R).mp (congrFun (hr (cls z)) i)
    choose v hv using hd
    exact ⟨v,funext fun i => by simpa [zsmul_eq_mul] using (hv i).symm⟩
  choose v hv using hdiff
  have hs (z : shortVectors x R) : v z ∈ shortVectors x 2 := by
    change ‖vectorAt x (v z)‖ ≤ 2
    have ha : ‖vectorAt x z.val‖ ≤ R := z.property
    have hb : ‖vectorAt x (rep (cls z)).val‖ ≤ R := (rep (cls z)).property
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (R:ℝ))
    calc
      _ = ‖vectorAt x ((R:ℤ) • v z)‖ := by
        rw [map_smul,← Int.cast_smul_eq_zsmul ℝ,norm_smul,Real.norm_eq_abs,
          Int.cast_natCast,abs_of_nonneg (by positivity)]
      _ ≤ (R:ℝ) * 2 := by
        rw [hv,map_sub]
        exact (norm_sub_le _ _).trans (by linarith)
  let f : shortVectors x R → (Fin n → ZMod R) × shortVectors x 2 :=
    fun z => (res z,⟨v z,hs z⟩)
  have hf : Function.Injective f := by
    intro z w he
    have hc : cls z = cls w := Subtype.ext (congrArg Prod.fst he)
    have he' : v z = v w := congrArg (fun a => a.2.val) he
    have ht := hv z
    rw [hc,he',hv] at ht
    exact Subtype.ext (by simpa using ht.symm)
  have hcard : Nat.card (Fin n → ZMod R) = R^n := by
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  simpa only [Nat.card_prod,hcard] using Nat.card_le_card_of_injective f hf

theorem normalizedCount_le (x : RealSL n) (m : ℕ) : normalizedCount m x ≤ vectorCount 2 x := by
  have hc : vectorCount ((m:ℝ)+1) x ≤ ENNReal.ofReal (((m:ℝ)+1)^n) * vectorCount 2 x := by
    unfold vectorCount
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,← Nat.cast_pow,ENNReal.ofReal_natCast]
    exact_mod_cast shortVectors_modulo x (Nat.succ_pos m)
  unfold normalizedCount
  refine (mul_le_mul_left hc _).trans ?_
  rw [mul_comm (ENNReal.ofReal _),mul_assoc,← ENNReal.ofReal_mul (by positivity),
    mul_one_div_cancel (by positivity),ENNReal.ofReal_one,mul_one]

end LottTheorems.Simplex.Kim
