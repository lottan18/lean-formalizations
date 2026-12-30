import GroupIntersective.LevelCodes

/-! The Fourier-energy comparison (12.7), including both the CRT
reindexing and translation to exactly the level sum of Theorem A. -/
noncomputable section
open Real Finset
namespace GroupIntersective.Sparse
variable {R t d : ℕ} {D B X : ℝ} {S : Finset ℕ}

theorem family_coprime (hs : S ⊆ family D B t) :
    (firstModulus t B).Coprime (modulus S) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro s h
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (hs h)
  obtain ⟨hρ,hb,ht⟩ := mem_filter.mp hp
  have hpr := (mem_smallPrimes.mp hρ).1
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  unfold firstModulus
  apply Nat.Coprime.mul_right (hpr.coprime_iff_not_dvd.mpr ht)
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hq',hB⟩ := mem_smallPrimes.mp hq
  exact ((Nat.coprime_primes hpr hq').mpr
    (by intro he; subst q; exact hb.not_ge hB)).pow_right _

theorem family_modulus_pos (hs : S ⊆ family D B t) : 0 < modulus S :=
  prod_pos fun _ h => (family_size (hs h)).1

theorem shift_numerator (A : Finset ℤ) (ξ : ℝ) (R v : ℕ) {T : ℕ} (ht : 0 < T) :
    indicatorHat A (R*(v/(T:ℝ)+ξ)) =
      indicatorHat A (R*ξ + (↑(R*v%T):ℝ)/T) := by
  have he : (T:ℝ)*((R*v/T:ℕ):ℝ)+(↑(R*v%T):ℝ) = R*(v:ℝ) := by
    exact_mod_cast Nat.div_add_mod (R*v) T
  rw [← hat_periodic A (R*ξ + (↑(R*v%T):ℝ)/T) (↑(R*v/T:ℕ))]
  congr 1
  rw [Int.cast_natCast]
  field_simp
  linarith

private theorem compare_slice_aux (A : Finset ℤ) (ξ : ℝ) (R : ℕ) [NeZero R]
    (hn : 0 < modulus S) (hc : R.Coprime (modulus S)) :
    (∑ v ∈ numerators S, ∑ u ∈ range R,
      ‖indicatorHat A (u/(R:ℝ)+(v/(modulus S:ℝ)+ξ))‖^2) =
      R * ∑ b : ZMod R, ∑ a ∈ numerators S,
        ‖indicatorHat (slice A b) (R*ξ+a/(modulus S:ℝ))‖^2 := by
  let : NeZero (modulus S) := ⟨hn.ne'⟩
  rw [sum_congr rfl (fun (v : ℕ) _ => equation_12_6 A R (v/(modulus S:ℝ)+ξ)),← mul_sum,sum_comm]
  apply congrArg ((R:ℝ) * ·)
  apply sum_congr rfl
  intro b _
  refine Eq.trans ?_ (residue_permutation hc (fun a =>
    ‖indicatorHat (slice A b) (R*ξ+a/(modulus S:ℝ))‖^2))
  refine sum_congr rfl ?_
  intro v _
  rw [shift_numerator _ ξ R v hn]

theorem compare_slice (A : Finset ℤ) (ξ : ℝ) (hs : S ⊆ family D B t)
    [NeZero (firstModulus t B)] :
    let R := firstModulus t B
    (∑ v ∈ numerators S, ∑ u ∈ range R,
      ‖indicatorHat A (u/(R:ℝ)+(v/(modulus S:ℝ)+ξ))‖^2) =
      R * ∑ b : ZMod R, ∑ a ∈ numerators S,
        ‖indicatorHat (slice A b) (R*ξ+a/(modulus S:ℝ))‖^2 :=
  compare_slice_aux A ξ _ (family_modulus_pos hs) (family_coprime hs)

theorem equation_12_7 {P : Finset (ℕ × ℕ)} (h : ∀ p ∈ P, InClass D B t d p)
    [NeZero (firstModulus t B)] (A : Finset ℤ) (ξ : ℝ) :
    let R := firstModulus t B
    (∑ p ∈ P, ‖indicatorHat A (point p+ξ)‖^2) ≤
      R * ∑ b : ZMod R, ∑ S ∈ (family D B t).powersetCard d, ∑ a ∈ numerators S,
        ‖indicatorHat (slice A b) (R*ξ+a/(modulus S:ℝ))‖^2 := by
  intro R
  apply (energy_crt h A ξ).trans_eq
  rw [sum_comm (s:=univ),mul_sum]
  apply sum_congr rfl
  intro S hs
  exact compare_slice A ξ (mem_powersetCard.mp hs).1

theorem level_comparison {P : Finset (ℕ × ℕ)} (h : ∀ p ∈ P, InClass D B t d p)
    [NeZero (firstModulus t B)] {A : Finset ℤ} (ξ : ℝ) (hA : A ⊆ box X) (hx : 0 ≤ X) :
    let R := firstModulus t B
    (∑ p ∈ P, ‖indicatorHat A (point p+ξ)‖^2) ≤
      R * ∑ b : ZMod R, levelEnergy (signal A X ξ b) (length X b) (family D B t) d := by
  intro R
  apply (equation_12_7 h A ξ).trans_eq
  simp only [modulated_hat _ hA hx,levelEnergy,R]

end GroupIntersective.Sparse
