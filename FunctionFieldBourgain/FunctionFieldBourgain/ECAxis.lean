import FunctionFieldBourgain.ECSingular

/-! # The axis system in dimension two -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset LLWProof
open scoped Classical
variable {I J T E ι : Type*} [Fintype I] [Fintype J] [Fintype T]
    [Field E] [Fintype E] [Fintype ι] {d : I → ℕ} {k p : ℕ}

/-- Count the ignored coordinate in the two-dimensional embedding.
The Jacobian columns for that coordinate are zero. -/
theorem singular_axis (hk : 0 < k) (hk' : ∀ i, d i ≤ k) (hd : ∀ i, 0 < d i)
    (hi : Function.Injective d) (hp : ∀ i, (d i:E) ≠ 0)
    (x y : T → J → E) (hx : Function.Injective (fun t => (x t,y t)))
    (hr : ∀ t, (derivativeMatrix d (x t)).rank < Fintype.card I) :
    Fintype.card T ≤ 2*k^Fintype.card J *
      Fintype.card E^(Fintype.card I-1 + Fintype.card J) := by
  let S := univ.image x
  have hs (u : S) : (derivativeMatrix d (u.val)).rank < Fintype.card I := by
    obtain ⟨t,_,he⟩ := mem_image.mp u.2
    rw [← he]
    exact hr t
  have hh := lemma_2_1 hk hk' hd hi hp (fun u : S => u.val) Subtype.val_injective hs
  let f (t : T) : ↥S × (J → E) := (⟨x t,mem_image_of_mem x (mem_univ t)⟩,y t)
  have hf : Function.Injective f := by
    intro t u h
    exact hx (congrArg (fun z : ↥S × (J → E) => (z.1.val,z.2)) h)
  refine (Fintype.card_le_of_injective f hf).trans ?_
  rw [Fintype.card_prod,Fintype.card_fun,pow_add,← mul_assoc]
  exact Nat.mul_le_mul_right _ hh

theorem independent_nz (E : Type*) [Field E] [Fact p.Prime] [CharP E p] (r : ι → ℕ)
    (i : ↥(independent p r)) : (i.val:E) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff E p]
  obtain ⟨j,hj,he⟩ := mem_image.mp i.property
  rw [← he]
  exact Nat.not_dvd_ordCompl (Fact.out : p.Prime) (mem_shadow.mp hj).1.ne'

theorem lemma_2_1_axis [Fact p.Prime] [CharP E p] (r : ι → ℕ)
    (hk : 0 < (independent p r).sup id)
    (x y : T → J → E) (hx : Function.Injective (fun t => (x t,y t)))
    (hr : ∀ t, (derivativeMatrix (fun i : ↥(independent p r) => i.val) (x t)).rank <
      (independent p r).card) :
    Fintype.card T ≤ 2*((independent p r).sup id)^Fintype.card J *
      Fintype.card E^((independent p r).card-1 + Fintype.card J) := by
  have hb (i : ↥(independent p r)) : i.val ≤ (independent p r).sup id :=
    le_sup (f:=id) i.property
  simpa only [Fintype.card_coe] using singular_axis hk hb
    (fun i => independent_pos i.property) Subtype.val_injective (independent_nz E r)
    x y hx (fun t => by rw [Fintype.card_coe]; exact hr t)

end FunctionFieldBourgain.EC
