import GroupIntersective.Scale

/-! The polynomial in equation (4.1) has integral coefficients.
Substitute the affine polynomial into the root factorization, then
combine the coprime divisors coefficient by coefficient. -/
noncomputable section
open Polynomial Finset PadicInt
namespace GroupIntersective
variable {h : ℤ[X]} (hi : IsIntersective h)

def shifted (ℓ : ℕ) : ℤ[X] := h.comp (C (residue hi ℓ) + C (ℓ:ℤ) * X)

theorem residue_padic {ℓ : ℕ} (hℓ : 0 < ℓ) (p : ℕ) [hp : Fact p.Prime] :
    (p:ℤ_[p]) ^ ℓ.factorization p ∣ (residue hi ℓ:ℤ_[p]) - rootAt h hi p := by
  have hdiv := ((hp.out.pow_dvd_iff_le_factorization hℓ.ne').mpr le_rfl)
  have hr := (Int.natCast_dvd_natCast.mpr hdiv).trans (residue_congr hi ℓ)
  rw [Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff (p:=p)] at hr
  push_cast at hr
  have ht := dvd_sub hr (positiveResidue_padic h hi hℓ p)
  rwa [sub_sub_sub_cancel_right] at ht

private theorem compose_root_dvd {R : Type*} [CommRing R] (F f : R[X]) (z : R) :
    (F - C z)^rootMultiplicity z f ∣ f.comp F := by
  obtain ⟨g,hg⟩ := pow_rootMultiplicity_dvd f z
  have he := congrArg (fun u : R[X] => u.comp F) hg
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp] at he
  exact ⟨_,he⟩

theorem local_coeff_dvd {ℓ : ℕ} (hℓ : 0 < ℓ) (p : ℕ) [hp : Fact p.Prime] (i : ℕ) :
    (p:ℤ) ^ (ℓ.factorization p * multiplicity hi p) ∣ (shifted hi ℓ).coeff i := by
  let z := rootAt h hi p
  let e := ℓ.factorization p
  let φ := Int.castRingHom ℤ_[p]
  let F := C (residue hi ℓ : ℤ_[p]) + C (ℓ:ℤ_[p]) * X
  have hl : (p:ℤ_[p])^e ∣ (ℓ:ℤ_[p]) := by
    exact_mod_cast (map_dvd (Nat.castRingHom ℤ_[p])
      ((hp.out.pow_dvd_iff_le_factorization hℓ.ne').mpr le_rfl))
  have hdiv : C ((p:ℤ_[p]) ^ e) ∣ F - C z := by
    dsimp [F]
    rw [add_sub_right_comm, ← map_sub]
    exact dvd_add (map_dvd C (residue_padic hi hℓ p))
      (dvd_mul_of_dvd_left (map_dvd C hl) _)
  have hpoly : C ((p:ℤ_[p]) ^ (e * multiplicity hi p)) ∣ (shifted hi ℓ).map φ := by
    rw [pow_mul, map_pow, shifted, map_comp]
    have he : (C (residue hi ℓ) + C (ℓ:ℤ) * X).map φ = F := by simp [F,φ]
    rw [he,multiplicity_eq hi p]
    apply (pow_dvd_pow_of_dvd hdiv _).trans
    exact compose_root_dvd F (h.map φ) z
  have hc := (C_dvd_iff_dvd_coeff _ _).mp hpoly i
  rw [coeff_map] at hc
  exact (PadicInt.pow_p_dvd_int_iff _ _).mp hc

theorem scale_dvd_shifted {ℓ : ℕ} (hℓ : 0 < ℓ) :
    C (scale hi ℓ : ℤ) ∣ shifted hi ℓ := by
  rw [scale_eq, Nat.cast_prod, C_dvd_iff_dvd_coeff]
  intro i
  apply prod_dvd_of_coprime
  · intro p hp q hq hpq
    apply Int.isCoprime_iff_nat_coprime.mpr
    simp only [Int.natAbs_natCast]
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) hpq
  · intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [Nat.cast_pow]
    exact local_coeff_dvd hi hℓ p i

/-- The auxiliary polynomial h_ℓ, for positive ℓ. -/
def auxiliary (ℓ : ℕ) : ℤ[X] :=
  if hℓ : 0 < ℓ then (scale_dvd_shifted hi hℓ).choose else 0

theorem auxiliary_spec {ℓ : ℕ} (hℓ : 0 < ℓ) :
    shifted hi ℓ = C (scale hi ℓ : ℤ) * auxiliary hi ℓ := by
  rw [auxiliary,dif_pos hℓ]
  exact (scale_dvd_shifted hi hℓ).choose_spec

theorem auxiliary_eval {ℓ : ℕ} (hℓ : 0 < ℓ) (n : ℤ) :
    h.eval (residue hi ℓ + ℓ*n) = (scale hi ℓ : ℤ) * (auxiliary hi ℓ).eval n := by
  simpa [shifted,eval_comp] using congrArg (eval n) (auxiliary_spec hi hℓ)

@[simp] theorem auxiliary_one : auxiliary hi 1 = h := by
  simpa [shifted] using (auxiliary_spec hi (ℓ:=1) one_pos).symm

end GroupIntersective
