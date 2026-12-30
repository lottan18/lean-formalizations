import Progressions.BadPrimeScale

/-! The estimate with the sum over pairs in (2.6), including repeated
occurrences of the same prime. The ordered off-diagonal sum also bounds
the sum over unordered pairs. -/

open Finset Real PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BadPrime
open PrimeBounds

open Filter MvPolynomial
variable {ι : Type} {n J D C w H k : ℕ} {U : Finset ι} {M : Fin n → ℕ}
  {Q : ι → MvPolynomial (Fin n) ℤ} {Z b : ℝ}

/-- A prime may occur for more than one index. -/
def score (S : Finset ℕ) (Q : ι → MvPolynomial (Fin n) ℤ) (U : Finset ι)
    (z : Fin n → ℤ) := ∑ i ∈ U, mass (dividing S (eval z (Q i)))

def primesAt (S : Finset ℕ) (Q : ι → MvPolynomial (Fin n) ℤ) (U : Finset ι)
    (z : Fin n → ℤ) :=
  S.filter (fun p : ℕ => ∃ i ∈ U, (p:ℤ) ∣ eval z (Q i))

theorem score_le (S : Finset ℕ) (z : Fin n → ℤ) (hu : U.card ≤ J) :
    score S Q U z ≤ J * mass (primesAt S Q U z) := by
  apply le_trans (b := ∑ _i ∈ U, mass (primesAt S Q U z))
  · apply sum_le_sum
    intro i hi
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => by positivity)
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,i,hi,(mem_filter.mp hp).2⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (mass_nonneg _)

theorem score_domination (S : Finset ℕ) (z : Fin n → ℤ) (hu : U.card ≤ J)
    (hb : 0 ≤ b) (hb' : b*J ≤ k) :
    exp (b * score S Q U z) - 1 ≤ exp ((k:ℝ) * mass (primesAt S Q U z)) - 1 := by
  apply sub_le_sub_right _ _
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left (score_le _ _ hu) hb).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb' (mass_nonneg _)

theorem score_moment (hk : 0 < k) (hb : 0 ≤ b) (hb' : b*J ≤ k) (hw : 1 < w)
    (hz : 2 ≤ Z) (hH : 0 < H) (hM : ∀ j, H ≤ M j) (a : Fin n → ℤ)
    (h : Controlled Q U w J D C) :
    average (fun x : Values M => exp (b * score (window w Z) Q U (point a x)) - 1) ≤
      estimate n (J*D) k (C*J) w ((log Z)^k / H) := by
  apply (average_mono (fun x : Values M => score_domination (Q := Q) (window w Z)
    (point a x) h.count hb hb')).trans
  exact family_moment hk le_rfl hw hz hH hM h (fun _ _ hp => mem_filter.mp hp)

theorem scores_small {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (n J D C : ℕ) (hk : 0 < k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 4*k + 4 ≤ h →
    ∀ M : Fin n → ℕ, (∀ j, (stepLimit h (size ρ X)).sqrt ≤ M j) →
    ∀ {ι : Type} (U : Finset ι) (Q : ι → MvPolynomial (Fin n) ℤ)
      (a : Fin n → ℤ) (b Z : ℝ), 0 ≤ b → b*J ≤ k → Z ≤ ceiling (size ρ X) →
    Controlled Q U (level ρ X) J D C →
    average (fun x : Values M =>
      exp (b * score (window (level ρ X) Z) Q U (point a x)) - 1) ≤ ε := by
  filter_upwards [eventually_small hρ hρ' n J D C hk hε] with X hx
  intro h hh M hM ι U Q a b Z hb hb' hz hq
  apply (average_mono (fun x : Values M => score_domination (Q := Q)
    (window (level ρ X) Z) (point a x) hq.count hb hb')).trans
  apply hx h hh M hM U Q a _ _ le_rfl hq
  intro x p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hpr,hpw,hpZ⟩ := mem_window.mp hp
  exact ⟨mem_window.mpr ⟨hpr,hpw,hpZ.trans hz⟩,he⟩

/-- The coordinate assumptions in Proposition 2.1. -/
structure System (Q : ι → MvPolynomial (Fin n) ℤ) (U : Finset ι) (W J D C : ℕ) : Prop where
  count : U.card ≤ J
  degree : ∀ i ∈ U, (Q i).totalDegree ≤ D
  height : ∀ i ∈ U, ∀ r, (coeff r (Q i)).natAbs ≤ W^C
  distinct : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 1 ≤ (Q i - Q j).totalDegree

theorem nonconstant_term {P : MvPolynomial (Fin n) ℤ} (hp : 1 ≤ P.totalDegree) :
    ∃ r, r ≠ 0 ∧ coeff r P ≠ 0 := by
  by_contra! hz
  have he : P = MvPolynomial.C (coeff 0 P) := by
    ext r
    rw [coeff_C]
    by_cases h : r = 0
    · rw [h,if_pos rfl]
    rw [if_neg (Ne.symm h),hz r h]
  rw [he,totalDegree_C] at hp
  omega

def difference (Q : ι → MvPolynomial (Fin n) ℤ) (t : ι × ι) := Q t.1 - Q t.2

theorem card_pairs (h : U.card ≤ J) : U.offDiag.card ≤ J*J := by
  apply (card_le_card (show U.offDiag ⊆ U ×ˢ U from fun t ht =>
    mem_product.mpr ⟨(mem_offDiag.mp ht).1,(mem_offDiag.mp ht).2.1⟩)).trans
  rw [card_product]
  exact Nat.mul_le_mul h h

theorem System.differences (h : System Q U (primorial w) J D C) (hw : 1 < w) :
    Controlled (difference Q) U.offDiag w (J*J) D (C+1) := by
  have hp : 2 ≤ primorial w := Nat.le_of_dvd (primorial_pos _)
    (Nat.prime_two.dvd_primorial_iff.mpr hw)
  refine ⟨card_pairs h.count,?_,?_⟩
  · intro t ht
    obtain ⟨hi,hj,_⟩ := mem_offDiag.mp ht
    exact (totalDegree_sub _ _).trans (max_le (h.degree _ hi) (h.degree _ hj))
  · intro t ht
    obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp ht
    obtain ⟨r,_,hr⟩ := nonconstant_term (h.distinct _ hi _ hj hne)
    refine ⟨r,hr,?_⟩
    rw [difference,coeff_sub,pow_succ]
    apply (Int.natAbs_sub_le _ _).trans
    apply (Nat.add_le_add (h.height _ hi r) (h.height _ hj r)).trans
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ hp

/-- The corrected bad-prime moment in Proposition 2.1, for the sum over
all distinct ordered pairs and the sieve cutoff `R^(log R)`. -/
theorem proposition_2_1_moment {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (n J D C : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 4*k + 4 ≤ h →
    ∀ M : Fin n → ℕ, (∀ j, (stepLimit h (size ρ X)).sqrt ≤ M j) →
    ∀ {ι : Type} (U : Finset ι) (Q : ι → MvPolynomial (Fin n) ℤ)
      (a : Fin n → ℤ) (b R : ℝ), 0 ≤ b → b*(J*J) ≤ k → 1 ≤ R → R ≤ size ρ X →
    System Q U (modulus ρ X) J D C →
    average (fun x : Values M => exp (b * score (window (level ρ X) (R ^ log R))
      (difference Q) U.offDiag (point a x)) - 1) ≤ ε := by
  filter_upwards [scores_small hρ hρ' n (J*J) D (C+1) hk hε,
    (level_large hρ).eventually (eventually_gt_atTop 1)] with X hx hw
  intro h hh M hM ι U Q a b R hb hb' hr hr' hq
  exact hx h hh M hM U.offDiag (difference Q) a b _ hb
    (by simpa only [Nat.cast_mul] using hb') (sieve_ceiling hr hr') (hq.differences hw)

/-- Coordinate residues can differ. A nonconstant monomial of the
difference survives multiplication by W and the arbitrary constant shift. -/
def adjusted (W : ℕ) (Q : ι → MvPolynomial (Fin n) ℤ) (B : ι → ℤ) (t : ι × ι) :=
  MvPolynomial.C (W:ℤ) * difference Q t + MvPolynomial.C (B t.1 - B t.2)

theorem eval_adjusted (W : ℕ) (Q : ι → MvPolynomial (Fin n) ℤ) (B : ι → ℤ)
    (t : ι × ι) (x : Fin n → ℤ) :
    eval x (adjusted W Q B t) =
      ((W:ℤ)*eval x (Q t.1) + B t.1) - ((W:ℤ)*eval x (Q t.2) + B t.2) := by
  rw [adjusted,difference,map_add,eval_mul,eval_C,eval_C,map_sub]
  ring

theorem System.adjusted_control (h : System Q U (primorial w) J D C)
    (hw : 1 < w) (B : ι → ℤ) :
    Controlled (adjusted (primorial w) Q B) U.offDiag w (J*J) D (C+2) := by
  have hp : 2 ≤ primorial w := Nat.le_of_dvd (primorial_pos _)
    (Nat.prime_two.dvd_primorial_iff.mpr hw)
  refine ⟨card_pairs h.count,?_,?_⟩
  · intro t ht
    apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      exact (h.differences hw).degree t ht
    rw [totalDegree_C]
    exact Nat.zero_le _
  · intro t ht
    obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp ht
    obtain ⟨r,hr,hv⟩ := nonconstant_term (h.distinct _ hi _ hj hne)
    have he : coeff r (adjusted (primorial w) Q B t) =
        (primorial w:ℤ) * coeff r (difference Q t) := by
      rw [adjusted,coeff_add,coeff_C_mul,coeff_C,if_neg (Ne.symm hr),add_zero]
    refine ⟨r,?_,?_⟩
    · rw [he]
      exact mul_ne_zero (by have := primorial_pos w; positivity) hv
    rw [he,Int.natAbs_mul,Int.natAbs_natCast,pow_succ',difference,coeff_sub]
    apply Nat.mul_le_mul_left
    apply (Int.natAbs_sub_le _ _).trans
    apply (Nat.add_le_add (h.height _ hi r) (h.height _ hj r)).trans
    rw [← mul_two,pow_succ]
    exact Nat.mul_le_mul_left _ hp

end Progressions.BadPrime

