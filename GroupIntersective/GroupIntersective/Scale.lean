import GroupIntersective.Roots

/-! Section 4 of arXiv 2605.16216v2. The representative is in (−ℓ,0].
The scale at each prime is determined by root multiplicity in ℤ_p. -/
noncomputable section
open Polynomial Finset PadicInt
namespace GroupIntersective
variable {h : ℤ[X]} (hi : IsIntersective h)

def residue (ℓ : ℕ) : ℤ :=
  if positiveResidue h hi ℓ = 0 then 0 else (positiveResidue h hi ℓ : ℤ) - ℓ

theorem residue_bounds {ℓ : ℕ} (hℓ : 0 < ℓ) :
    -(ℓ:ℤ) < residue hi ℓ ∧ residue hi ℓ ≤ 0 := by
  have ht := positiveResidue_lt h hi hℓ
  unfold residue
  split <;> omega

theorem residue_congr (ℓ : ℕ) : (ℓ:ℤ) ∣ residue hi ℓ - positiveResidue h hi ℓ := by
  unfold residue
  split
  · rename_i he
    simp [he]
  · rw [sub_right_comm, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_refl _)

theorem residue_coherent {ℓ v : ℕ} (hv : 0 < v) (hd : ℓ ∣ v) :
    (ℓ:ℤ) ∣ residue hi v - residue hi ℓ := by
  have h₁ := (Int.natCast_dvd_natCast.mpr hd).trans (residue_congr hi v)
  have h₂ := (positiveResidue_coherent h hi hv hd).symm.dvd
  have hh := dvd_sub (dvd_add h₁ h₂) (residue_congr hi ℓ)
  rwa [sub_add_sub_cancel, sub_sub_sub_cancel_right] at hh

theorem residue_dvd {ℓ : ℕ} (hℓ : 0 < ℓ) : (ℓ:ℤ) ∣ h.eval (residue hi ℓ) := by
  obtain ⟨x,hx⟩ := residue_congr hi ℓ
  convert positiveResidue_dvd h hi hℓ x using 2
  linarith

def multiplicity (p : ℕ) : ℕ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    rootMultiplicity (rootAt h hi p) (h.map (Int.castRingHom ℤ_[p]))
  else 0

theorem multiplicity_eq (p : ℕ) [hp : Fact p.Prime] : multiplicity hi p =
    rootMultiplicity (rootAt h hi p) (h.map (Int.castRingHom ℤ_[p])) := by
  rw [multiplicity,dif_pos hp.out]

theorem multiplicity_pos {p : ℕ} (hp : p.Prime) : 0 < multiplicity hi p := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : h ≠ 0 := by
    obtain ⟨x,hx,_⟩ := hi 1 one_pos
    intro he
    simp [he] at hx
  have hm : h.map (Int.castRingHom ℤ_[p]) ≠ 0 := by
    exact fun he => hn ((Polynomial.map_injective _ (by exact Int.cast_injective)).eq_iff.mp
      (by simpa using he : h.map (Int.castRingHom ℤ_[p]) = (0:ℤ[X]).map (Int.castRingHom ℤ_[p])))
  rw [multiplicity_eq hi p, rootMultiplicity_pos hm, IsRoot.def]
  simpa [aeval_def, eval₂_eq_eval_map] using rootAt_eval h hi p

/-- The completely multiplicative scale λ. Only positive arguments are used. -/
def scale (ℓ : ℕ) : ℕ :=
  ℓ.factorization.prod (fun p j => p ^ (j * multiplicity hi p))

theorem scale_eq (ℓ : ℕ) : scale hi ℓ =
    ∏ p ∈ ℓ.primeFactors, p^(ℓ.factorization p * multiplicity hi p) := by
  simp [scale, Finsupp.prod]

theorem scale_pos (ℓ : ℕ) : 0 < scale hi ℓ := by
  rw [scale_eq]
  exact prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem scale_mul {ℓ q : ℕ} (hℓ : 0 < ℓ) (hq : 0 < q) :
    scale hi (ℓ*q) = scale hi ℓ * scale hi q := by
  simp only [scale, Nat.factorization_mul hℓ.ne' hq.ne']
  exact Finsupp.prod_add_index' (by simp) (by intros; rw [Nat.add_mul, pow_add])

theorem le_scale {ℓ : ℕ} (hℓ : 0 < ℓ) : ℓ ≤ scale hi ℓ := by
  rw [scale_eq]
  calc
    ℓ = ∏ p ∈ ℓ.primeFactors, p ^ ℓ.factorization p :=
      Nat.prod_primeFactors_pow_factorization hℓ.ne'
    _ ≤ _ := prod_le_prod' fun p hp => pow_le_pow_right₀
      (Nat.prime_of_mem_primeFactors hp).one_le
      (Nat.le_mul_of_pos_right _ (multiplicity_pos hi (Nat.prime_of_mem_primeFactors hp)))

@[simp] theorem scale_one : scale hi 1 = 1 := by simp [scale_eq]
@[simp] theorem residue_one : residue hi 1 = 0 := by
  have ht := residue_bounds hi (ℓ:=1) one_pos
  omega

end GroupIntersective
