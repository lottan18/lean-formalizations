import FunctionFieldSarkozy.TheoremF

/-! Lemma 3.5 by additive orthogonality and multiplication by units. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset Filter Real
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {ρ : AddChar K[X] ℂ} {r : K[X]}
  {A : Type*} [CommRing A] [Fintype A] {θ : AddChar A ℂ}

omit [Fintype K] in
theorem primitive (h : Denominator ρ r) : (residueChar h.1 ρ).IsPrimitive := by
  intro x hx he
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
  apply hx
  rw [AdjoinRoot.mk_eq_zero,← h.2 f]
  intro g
  have hh := congrArg (fun ν : AddChar (AdjoinRoot r) ℂ => ν (AdjoinRoot.mk r (-g))) he
  change residueChar h.1 ρ (AdjoinRoot.mk r f * AdjoinRoot.mk r (-g)) = 1 at hh
  rwa [← map_mul,residueChar_mk h,AddChar.inv_apply,mul_neg,neg_neg] at hh

theorem shift_gauss (θ : AddChar A ℂ) (ν : AddChar (Additive Aˣ) ℂ) (a : Additive Aˣ) :
    gauss (θ.mulShift a.toMul.val) ν = gauss θ ν * ν a := by
  have he := Equiv.sum_comp (Equiv.addLeft a) (fun u : Additive Aˣ => θ u.toMul.val * ν (-u))
  unfold gauss
  rw [← he,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  change θ (a.toMul.val * u.toMul.val) * ν (-u) =
    θ (a.toMul.val * u.toMul.val) * ν (-(a+u)) * ν a
  rw [mul_assoc,← AddChar.map_add_eq_mul,neg_add_rev,neg_add_cancel_right]

theorem shift_inner (h : θ.IsPrimitive) (u v : Additive Aˣ) :
    ∑ x : A, θ (x*u.toMul.val) * conj (θ (x*v.toMul.val)) =
      if u = v then (Fintype.card A:ℂ) else 0 := by
  have he : ∑ x : A, θ (x*u.toMul.val) * conj (θ (x*v.toMul.val)) =
      ∑ x, (θ.mulShift (u.toMul.val-v.toMul.val)) x := by
    refine sum_congr rfl fun x _ => ?_
    rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,AddChar.mulShift_apply,mul_comm _ x,
      mul_sub,sub_eq_add_neg]
  rw [he]
  split
  · next h' => rw [h',sub_self,AddChar.mulShift_zero]; simp
  next h' => exact AddChar.sum_eq_zero_of_ne_one (h (sub_ne_zero.mpr
    (fun e => h' (Additive.toMul.injective (Units.ext e)))))

theorem second_moment (h : θ.IsPrimitive) (ν : AddChar (Additive Aˣ) ℂ) :
    ∑ x : A, ‖gauss (θ.mulShift x) ν‖^2 =
      (Fintype.card (Additive Aˣ):ℝ) * (Fintype.card A:ℝ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.sq_norm,
    ← Complex.mul_conj,gauss,map_sum]
  simp only [Finset.sum_mul_sum]
  rw [sum_comm]
  have he (u v : Additive Aˣ) :
      (∑ x : A, θ.mulShift x u.toMul.val * ν (-u) *
        conj (θ.mulShift x v.toMul.val * ν (-v))) =
      if v = u then (Fintype.card A:ℂ) else 0 := by
    calc
      _ = (∑ x, θ (x*u.toMul.val) * conj (θ (x*v.toMul.val))) * (ν (-u) * conj (ν (-v))) := by
        rw [sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [AddChar.mulShift_apply,AddChar.mulShift_apply,map_mul (starRingEnd ℂ)]
        ring
      _ = _ := by
        rw [shift_inner h]
        by_cases hu : u = v
        · rw [hu,Complex.mul_conj,Complex.normSq_eq_norm_sq,AddChar.norm_apply]
          simp
        · simp [hu,Ne.symm hu]
  trans ∑ _ : Additive Aˣ, (Fintype.card A:ℂ)
  · refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    simp only [he,Fintype.sum_ite_eq']
  simp

theorem gauss_le (h : θ.IsPrimitive) (ν : AddChar (Additive Aˣ) ℂ) :
    ‖gauss θ ν‖ ≤ Real.sqrt (Fintype.card A:ℝ) := by
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Additive Aˣ) by positivity)
  rw [← second_moment h ν]
  let t (u : Additive Aˣ) := u.toMul.val
  let F (x : A) := ‖gauss (θ.mulShift x) ν‖^2
  have hi : Function.Injective t := fun _ _ e => Additive.toMul.injective (Units.ext e)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image t)) (f:=F) (fun x _ _ => sq_nonneg _))
  rw [sum_image hi.injOn]
  simp [F,t,shift_gauss,AddChar.norm_apply]

theorem lemma_3_5 (K : Type*) [Field K] [Fintype K] : GaussBound K := by
  intro ρ r h _ ν _
  refine (gauss_le (primitive h) ν).trans_eq ?_
  have hc : Fintype.card (AdjoinRoot r) = Fintype.card K ^ r.natDegree := by
    rw [Module.card_eq_pow_finrank (K:=K),
      (AdjoinRoot.powerBasis h.1.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
  rw [hc,Nat.cast_pow,Real.sqrt_eq_rpow,← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 1
  ring

end
end FunctionFieldSarkozy.Paper.Hayes
