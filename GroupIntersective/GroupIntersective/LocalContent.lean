import GroupIntersective.Bezout

/-! Local calculation for Lucier's content bound. Center the auxiliary
polynomial at the selected p-adic root, so the ℓ^m factor in its
first nonvanishing Taylor coefficient cancels the p-part of λ(ℓ). -/
noncomputable section
open Polynomial Finset PadicInt
namespace GroupIntersective

theorem content_dvd_coeff (f : ℤ[X]) {k i : ℕ} (hd : f.natDegree ≤ k) (hi : 0 < i) :
    (linearContent f k : ℤ) ∣ f.coeff i := by
  by_cases hik : i ≤ k
  · apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    exact Finset.gcd_dvd (f:=fun j => (f.coeff j).natAbs) (mem_Icc.mpr ⟨hi,hik⟩)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _

theorem content_dvd_taylor {R : Type*} [CommRing R] (f : ℤ[X]) (z : R)
    {k i : ℕ} (hd : f.natDegree ≤ k) (hi : 0 < i) :
    (linearContent f k : R) ∣ (taylor z (f.map (Int.castRingHom R))).coeff i := by
  have ht : C (linearContent f k:ℤ) ∣ f - C (f.coeff 0) := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    rw [coeff_sub,coeff_C]
    split
    · subst j
      simp
    · rw [sub_zero]
      exact content_dvd_coeff f hd (by omega)
  obtain ⟨g,hg⟩ := ht
  have hu := congrArg (fun F : ℤ[X] => taylor z (F.map (Int.castRingHom R))) hg
  simp only [Polynomial.map_sub,Polynomial.map_C,Polynomial.map_mul,
    taylor_apply,sub_comp,C_comp,mul_comp,Int.coe_castRingHom,Int.cast_natCast] at hu
  have hv := (C_dvd_iff_dvd_coeff _ _).mp (Dvd.intro _ hu.symm) i
  rwa [coeff_sub,coeff_C,if_neg hi.ne',sub_zero,← taylor_apply] at hv

section Local
variable {h : ℤ[X]} (hi : IsIntersective h) (p : ℕ) [hp : Fact p.Prime]

theorem multiplicity_le : multiplicity hi p ≤ h.natDegree := by
  rw [multiplicity_eq,rootMultiplicity_eq_natTrailingDegree,← taylor_apply]
  apply (natTrailingDegree_le_natDegree _).trans
  rw [natDegree_taylor]
  exact natDegree_map_le

theorem hasse_map (i : ℕ) {R : Type*} [CommRing R] (φ : ℤ →+* R) :
    (hasseDeriv i h).map φ = hasseDeriv i (h.map φ) := by
  ext j
  simp [coeff_map,hasseDeriv_coeff]

theorem multiplicity_nonzero :
    aeval (rootAt h hi p) (hasseDeriv (multiplicity hi p) h) ≠ 0 := by
  have hn : h ≠ 0 := by
    obtain ⟨x,hx,_⟩ := hi 1 one_pos
    intro he
    simp [he] at hx
  have hm : h.map (Int.castRingHom ℤ_[p]) ≠ 0 := by
    exact fun he => hn ((Polynomial.map_injective _ (by exact Int.cast_injective)).eq_iff.mp
      (by simpa using he : h.map (Int.castRingHom ℤ_[p]) = (0:ℤ[X]).map (Int.castRingHom ℤ_[p])))
  rw [aeval_def,eval₂_eq_eval_map,hasse_map,← taylor_coeff,multiplicity_eq,
    rootMultiplicity_eq_natTrailingDegree,← taylor_apply]
  exact trailingCoeff_nonzero_iff_nonzero.mpr (mt (taylor_eq_zero _ _).mp hm)

theorem local_power {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (ℓ:ℤ_[p]) ∣ (p:ℤ_[p])^ℓ.factorization p := by
  have hd := (hp.out.pow_dvd_iff_le_factorization hℓ.ne').mpr (le_refl _)
  have hu : IsUnit ((ℓ / p^ℓ.factorization p : ℕ):ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp.out hℓ.ne')))
  rw [← Nat.cast_pow,← hu.dvd_mul_right,← Nat.cast_mul,Nat.mul_div_cancel' hd]

theorem local_scale {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (ℓ:ℤ_[p])^multiplicity hi p ∣ (scale hi ℓ:ℤ_[p]) := by
  apply (pow_dvd_pow_of_dvd (local_power p hℓ) _).trans
  rw [← pow_mul,← Nat.cast_pow]
  apply _root_.map_dvd (Nat.castRingHom ℤ_[p])
  rw [scale_eq]
  by_cases hd : p ∣ ℓ
  · exact dvd_prod_of_mem (s:=ℓ.primeFactors) (fun q => q^(ℓ.factorization q * multiplicity hi q))
      (Nat.mem_primeFactors.mpr ⟨hp.out,hd,hℓ.ne'⟩)
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem local_auxiliary {ℓ : ℕ} (hℓ : 0 < ℓ) (i : ℕ) :
    ∃ y : ℤ_[p],
      (scale hi ℓ:ℤ_[p]) * (taylor y ((auxiliary hi ℓ).map (Int.castRingHom ℤ_[p]))).coeff i =
        aeval (rootAt h hi p) (hasseDeriv i h) * (ℓ:ℤ_[p])^i := by
  let z := rootAt h hi p
  let φ := Int.castRingHom ℤ_[p]
  have hdiv : (ℓ:ℤ_[p]) ∣ z - (residue hi ℓ:ℤ_[p]) :=
    (local_power p hℓ).trans (dvd_sub_comm.mpr (residue_padic hi hℓ p))
  obtain ⟨y,hy⟩ := hdiv
  refine ⟨y,?_⟩
  have he := congrArg (fun F : ℤ[X] => (F.map φ).comp (X + C y)) (auxiliary_spec hi hℓ)
  have hf : C (residue hi ℓ : ℤ_[p]) + C (ℓ:ℤ_[p]) * (X + C y) =
      C (ℓ:ℤ_[p]) * X + C z := by
    rw [mul_add,← map_mul,← hy,map_sub]
    ring
  simp only [φ,shifted,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_X,Int.coe_castRingHom,Int.cast_natCast,comp_assoc,
    add_comp,mul_comp,C_comp,X_comp,hf] at he
  rw [aeval_def,eval₂_eq_eval_map,hasse_map,← taylor_coeff,← comp_C_mul_X_coeff,taylor_apply,
    taylor_apply,comp_assoc,add_comp,X_comp,C_comp,← coeff_C_mul]
  exact congrArg (fun F : ℤ_[p][X] => F.coeff i) he.symm

theorem local_content {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (linearContent (auxiliary hi ℓ) h.natDegree : ℤ_[p]) ∣
      aeval (rootAt h hi p) (hasseDeriv (multiplicity hi p) h) := by
  let m := multiplicity hi p
  obtain ⟨y,hy⟩ := local_auxiliary hi p hℓ m
  have hd := content_dvd_taylor (auxiliary hi ℓ) y (auxiliary_degree hi hℓ).le
    (multiplicity_pos hi hp.out)
  have hn : (ℓ:ℤ_[p])^m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne')
  apply (mul_dvd_mul_iff_left hn).mp
  rw [mul_comm ((ℓ:ℤ_[p])^m) (aeval _ _),← hy]
  exact mul_dvd_mul (local_scale hi p hℓ) hd

end Local
end GroupIntersective
