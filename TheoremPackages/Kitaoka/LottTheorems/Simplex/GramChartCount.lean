import LottTheorems.Simplex.GramChart
import LottTheorems.Simplex.LocalCounts

/-! Counting the good projection chart and its fibers. -/
namespace LottTheorems.Simplex.GramChart.Frame
noncomputable section
open Matrix Finset
open scoped Classical
variable {s d k p : ℕ} {F : Type} [Field F] (E : Frame s d F)

theorem projection_surjective (c : Fin k → F) (hc : c ≠ 0) (v : Fin s → F) :
    ∃ X : Rows k d F, (E.proj X).vecMulLinear c = v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
  change c i ≠ 0 at hi
  let u := ∑ a, v a • E.W a
  have hu (a : Fin s) : u ⬝ᵥ E.U a = v a := by
    simp [u,sum_dotProduct,smul_dotProduct,E.dual]
  refine ⟨fun j => if j = i then (c i)⁻¹ • u else 0, ?_⟩
  funext a
  change ∑ j, c j * ((if j = i then (c i)⁻¹ • u else 0) ⬝ᵥ E.U a) = v a
  rw [Finset.sum_eq_single i]
  · simp [smul_dotProduct,hu,← mul_assoc,hi]
  · intro j _ hj
    simp [hj]
  · simp

/-- A nonzero relation among the projected rows costs s scalar constraints.
Record the relation and insert s free coordinates recoverably. -/
theorem bad_card [Fintype F] :
    Nat.card {X : Rows k d F // ¬ E.Good X} * (Fintype.card F)^s ≤
      (Fintype.card F)^k * (Fintype.card F)^(d*k) := by
  let Bad := {X : Rows k d F // ¬ E.Good X}
  have rel (X : Bad) : ∃ c : Fin k → F, c ≠ 0 ∧ (E.proj X.val).vecMulLinear c = 0 := by
    by_contra! h
    apply X.property
    apply bot_unique
    intro c hc
    change c = 0
    by_contra he
    exact h c he hc
  choose c hc hzero using rel
  let V := {v : Fin k → F // v ≠ 0}
  have sec (v : V) (w : Fin s → F) := E.projection_surjective v.val v.property w
  choose rep hrep using sec
  let u (X : Bad) : V := ⟨c X,hc X⟩
  let f : Bad × (Fin s → F) → (Fin k → F) × Rows k d F :=
    fun z => (c z.1,z.1.val + rep (u z.1) z.2)
  have get (X : Bad) (w : Fin s → F) : (E.proj (f (X,w)).2).vecMulLinear (f (X,w)).1 = w := by
    have hp : E.proj (f (X,w)).2 = E.proj X.val + E.proj (rep (u X) w) := by
      ext i a
      simp [proj,f,add_dotProduct]
    rw [hp]
    change c X ᵥ* (E.proj X.val + E.proj (rep (u X) w)) = w
    rw [Matrix.vecMul_add]
    exact (congrArg₂ (· + ·) (hzero X) (hrep (u X) w)).trans (zero_add _)
  have inj : Function.Injective f := by
    rintro ⟨X,w⟩ ⟨Y,z⟩ h
    have hw : w = z := (get X w).symm.trans ((congrArg
      (fun t : (Fin k → F) × Rows k d F => (E.proj t.2).vecMulLinear t.1) h).trans (get Y z))
    subst z
    have hc' : u X = u Y := Subtype.ext (congrArg Prod.fst h)
    have he : X.val + rep (u X) w = Y.val + rep (u Y) w := congrArg Prod.snd h
    rw [hc'] at he
    have hXY : X = Y := Subtype.ext (add_right_cancel he)
    rw [hXY]
  have h := Nat.card_le_card_of_injective f inj
  simpa only [Bad,Rows,Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin, ← pow_mul] using h

end
end LottTheorems.Simplex.GramChart.Frame
