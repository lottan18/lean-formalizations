import LottTheorems.Simplex.LocalLift

/-! Counting regular congruence classes in the lift. We count only residues,
not choices of integral representatives, and compare with the normalization
in the actual local density. -/
namespace LottTheorems.Simplex
noncomputable section
open Matrix Finset Filter Topology
variable {k d p b t : ℕ}

def regularGramCount (Δ : Fin (k+1) → Point d) (p n : ℕ) : ℕ :=
  Nat.card {U // residueGramEquations Δ p n U ∧ LocalGram.HasDual U}

namespace LocalGram

abbrev Regular (G : Rows k k ℤ) (d p b t : ℕ) :=
  {Z : Rows k d (ZMod (p^t)) // ∃ X : Rows k d ℤ,
    red (p^t) X = Z ∧ Good G p b t X ∧ HasDual (red p X)}

theorem red_eq_of_dvd {a m : ℕ} {X Y : Rows k d ℤ} (ha : a ∣ m)
    (h : red m X = red m Y) : red a X = red a Y := by
  funext i j
  have he : (X i j : ZMod m) = (Y i j : ZMod m) := congrFun (congrFun h i) j
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    (dvd_trans (by exact_mod_cast ha : (a:ℤ) ∣ (m:ℤ)) he)

/-- Counting the lifts across one digit without assuming a fixed pivot
minor, which can vary from one residue class to another. -/
theorem step [NeZero p] (G : Rows k k ℤ) (d : ℕ) {μ : ℤ}
    (hμ : (p:ℤ)^b * μ = 2) (hu : IsUnit (μ : ZMod p)) (ht : b < t) :
    Nat.card (Regular G d p b t) * p^(d*k) ≤
    Nat.card (Regular G d p b (t+1)) * p^(Nat.card (Upper k)) := by
  classical
  choose X hX hG hV using fun z : Regular G d p b t => z.property
  choose f hf hg using fun z => encode_digit hμ hu ht (hG z) (hV z)
  let Y := fun z H => liftRows p t (X z) (f z H).1
  have hy (z : Regular G d p b t) (H : Rows k d (ZMod p)) :
      HasDual (red p (Y z H)) := by
    dsimp only [Y]
    rw [red_lift_of_dvd _ _ _ (dvd_pow_self _ (by omega : t ≠ 0))]
    exact hV z
  let g : Regular G d p b t × Rows k d (ZMod p) →
      Regular G d p b (t+1) × (Upper k → ZMod p) := fun w =>
    (⟨red (p^(t+1)) (Y w.1 w.2), Y w.1 w.2, rfl, hg w.1 w.2, hy w.1 w.2⟩, (f w.1 w.2).2)
  have hg' : Function.Injective g := by
    rintro ⟨z,H⟩ ⟨w,L⟩ he
    have heq : red (p^(t+1)) (Y z H) = red (p^(t+1)) (Y w L) :=
      congrArg (fun a => a.1.val) he
    have hr := red_eq_of_dvd (pow_dvd_pow p (Nat.le_succ t)) heq
    dsimp only [Y] at hr
    rw [red_lift_of_dvd _ _ _ dvd_rfl, red_lift_of_dvd _ _ _ dvd_rfl, hX, hX] at hr
    have hzw : z = w := Subtype.ext hr
    subst w
    have hh : (f z H).1 = (f z L).1 := lift_digit_inj (t:=t) (X z) heq
    have hs := congrArg Prod.snd he
    have hhl : H = L := hf z (Prod.ext hh hs)
    rw [hhl]
  have he := Nat.card_le_card_of_injective g hg'
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul] using he

def target (Δ : Fin (k+1) → Point d) (n : ℕ) : Rows k k ℤ :=
  fun i j => (n:ℤ) * referenceGram Δ i j

theorem target_symm (Δ : Fin (k+1) → Point d) (n : ℕ) (i j : Fin k) :
    target Δ n i j = target Δ n j i := by
  change (n:ℤ) * (anchoredRows Δ i ⬝ᵥ anchoredRows Δ j) =
    (n:ℤ) * (anchoredRows Δ j ⬝ᵥ anchoredRows Δ i)
  rw [dotProduct_comm]

theorem regular_le_count [NeZero p] (Δ : Fin (k+1) → Point d) (n b t : ℕ) :
    Nat.card (Regular (target Δ n) d p b t) ≤ residueGramCount Δ (p^t) n := by
  have good (z : Regular (target Δ n) d p b t) :
      residueGramEquations Δ (p^t) n z.val := by
    obtain ⟨X,hx,hg,_⟩ := z.property
    have h (i j : Fin k) (hij : i ≤ j) : (p:ℤ)^t ∣ X i ⬝ᵥ X j - target Δ n i j :=
      (dvd_mul_right _ _).trans (hg i j hij)
    intro i j
    have h' : (p:ℤ)^t ∣ X i ⬝ᵥ X j - target Δ n i j := by
      rcases le_total i j with hl | hr
      · exact h i j hl
      · rw [dotProduct_comm,target_symm]
        exact h j i hr
    have hc : ((target Δ n i j : ℤ) : ZMod (p^t)) = ((X i ⬝ᵥ X j : ℤ) : ZMod (p^t)) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact_mod_cast h'
    rw [red_dot, hx] at hc
    simpa only [target,Int.cast_mul,Int.cast_natCast,dotProduct] using hc.symm
  exact Nat.card_le_card_of_injective
    (fun z : Regular (target Δ n) d p b t => (⟨z.val, good z⟩ :
      {U // residueGramEquations Δ (p^t) n U}))
    (by
      intro a b h
      have h' := congrArg Subtype.val h
      exact Subtype.ext h')

def factor (k d p t : ℕ) : ℝ :=
  (p:ℝ)^((t:ℝ)*k*((k:ℝ)+1-2*d)/2)

theorem factor_pos (k d p t : ℕ) [NeZero p] : 0 < factor k d p t :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)) _

theorem factor_step (k d p t : ℕ) [NeZero p] :
    factor k d p (t+1) * (p:ℝ)^(d*k) =
    factor k d p t * (p:ℝ)^(Nat.card (Upper k)) := by
  have hp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hc : (Nat.card (Upper k) : ℝ) * 2 = (k:ℝ) * (k+1) := by
    exact_mod_cast twice_upper_card k
  unfold factor
  rw [← Real.rpow_natCast _ (d*k), ← Real.rpow_natCast _ (Nat.card (Upper k)),
    ← Real.rpow_add hp, ← Real.rpow_add hp]
  congr 1
  push_cast
  linear_combination - (1/2) * hc

def mass (G : Rows k k ℤ) (d p b t : ℕ) : ℝ :=
  factor k d p t * Nat.card (Regular G d p b t)

theorem mass_step [NeZero p] (G : Rows k k ℤ) (d : ℕ) {μ : ℤ}
    (hμ : (p:ℤ)^b * μ = 2) (hu : IsUnit (μ : ZMod p)) (ht : b < t) :
    mass G d p b t ≤ mass G d p b (t+1) := by
  have h : (Nat.card (Regular G d p b t):ℝ) * (p:ℝ)^(d*k) ≤
      (Nat.card (Regular G d p b (t+1)):ℝ) * (p:ℝ)^(Nat.card (Upper k)) := by
    exact_mod_cast step G d hμ hu ht
  have hp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  apply le_of_mul_le_mul_right _ (pow_pos hp (d*k))
  unfold mass
  rw [mul_assoc, mul_assoc]
  apply (mul_le_mul_of_nonneg_left h (factor_pos k d p t).le).trans
  rw [mul_left_comm, mul_left_comm (factor k d p (t+1)), factor_step]

theorem mass_le_density (Δ : Fin (k+1) → Point d) (ρ : GramLocalDensities Δ)
    (n : ℕ) (hn : 0 < n) (q : Nat.Primes) {μ : ℤ}
    (hμ : (q.val:ℤ)^b * μ = 2) (hu : IsUnit (μ : ZMod q.val)) :
    mass (target Δ n) d q.val b (b+1) ≤ ρ.atPrime n q := by
  have : NeZero q.val := ⟨q.property.ne_zero⟩
  apply ge_of_tendsto (ρ.levelLimit n hn q)
  filter_upwards [eventually_ge_atTop (b+1)] with t ht
  have hm : mass (target Δ n) d q.val b (b+1) ≤ mass (target Δ n) d q.val b t := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih => exact ih.trans (mass_step _ d hμ hu ht)
  apply hm.trans
  refine mul_le_mul_of_nonneg_left ?_ (factor_pos k d q.val t).le
  exact_mod_cast regular_le_count (p:=q.val) Δ n b t

end LocalGram
end
end LottTheorems.Simplex

