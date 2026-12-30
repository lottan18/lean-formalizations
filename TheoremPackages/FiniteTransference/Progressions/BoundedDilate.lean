import Progressions.BoundedPET

/-! Remove the common integer multiplier from the extracted directions.
Two copies of an ordinary side suffice for a short dilated side. The
comparison uses only an injection of samples and a second moment. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

variable {G : Type*} [Fintype G] [AddCommGroup G]
  {S : Type*} [Fintype S] [Nonempty S] {n K L H : ℕ}

omit [Nonempty S] in
theorem power_head (A : Fin (n+1) → S → G) (f : G → ℝ) :
    power A f = boxPower (uniformWeight S) (A 0) (fun j : Fin n => A j.succ) f := by
  rw [← power_reindex (finSuccEquiv n).symm,← power_prepend]
  congr 1
  funext j
  cases j <;> simp [prepend]

def single (q : S → G) (_ : Fin 1) := q
def duplicate (q : S → G) (_ : Fin 2) := q

theorem single_identity (q : S → G) (f : G → ℝ) :
    power (single q) f = average (fun p => average (delta f (diff q p))) := by
  rw [power_head,freeze]
  simp only [power_nil,single]

theorem single_lower (q : S → G) (f : G → ℝ) :
    average f ^ 2 ≤ power (single q) f := by
  have he : power (single q) f = average (fun x =>
      (average (fun t => f (x + q t)))^2) := by
    rw [power_head,power_energy]
    have hu (s : Samples (Fin 0) S) (x : G) :
        directionAverage (uniformWeight S) q f
          (otherCornerShift (fun _ => q) s) x = average (fun t => f (x + q t)) := by
      simp [directionAverage,uniformWeight,cornerProduct,otherCornerShift,average,← mul_sum]
      ring
    simp only [cubeEnergy,single,hu,average_const]
  have ha : average (fun x => average (fun t => f (x+q t))) = average f := by
    rw [average_comm]
    have hj (t : S) : average (fun x => f (x+q t)) = average f :=
      average_equiv (Equiv.addRight (q t)) f
    simp only [hj,average_const]
  rw [he,← ha]
  exact dyadic_jensen 1 _

theorem duplicate_lower (q : S → G) (f : G → ℝ) :
    average (fun p => average (delta f (diff q p)) ^ 2) ≤ power (duplicate q) f := by
  rw [power_head,freeze]
  exact average_mono fun p => single_lower q (delta f (diff q p))

/-- Two ordinary interval samples arising from a common random translate
of two shorter dilated samples. -/
def embedded (h : (K+1)*L ≤ H) (u z : Fin L) : Fin H :=
  ⟨z.val + K*(u.val+1), by
    have : K*(u.val+1) ≤ K*L := Nat.mul_le_mul_left K u.isLt
    rw [add_mul,one_mul] at h
    omega⟩

theorem embedded_injective (hk : 0 < K) (h : (K+1)*L ≤ H) (u : Fin L) :
    Function.Injective (fun p : Fin L × Fin L =>
      (embedded h u p.2,embedded h p.1 p.2)) := by
  rintro ⟨v,z⟩ ⟨v',z'⟩ he
  have hz : z = z' := Fin.ext (Nat.add_right_cancel (congrArg (fun p => p.1.val) he))
  subst z'
  have hv : v = v' := by
    apply Fin.ext
    have ha : z.val + K*(v.val+1) = z.val + K*(v'.val+1) :=
      congrArg (fun p => p.2.val) he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel ha))
  rw [hv]

omit [Fintype G] in
theorem embedded_line (h : (K+1)*L ≤ H) (u z : Fin L) (q : G) :
    line H q (embedded h u z) = line L q z + line L ((K:ℤ) • q) u := by
  unfold line
  rw [← mul_smul,← add_smul]
  congr 1
  simp only [pick,embedded,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  ring

omit [Fintype G] in
theorem embedded_diff (h : (K+1)*L ≤ H) (u v z : Fin L) (q : G) :
    diff (line H q) (embedded h u z,embedded h v z) =
    diff (line L ((K:ℤ) • q)) (u,v) := by
  simp only [diff,embedded_line,add_sub_add_left_eq_sub]

theorem injection_average {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (e : X → Y) (he : Function.Injective e) (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y) :
    average (fun x => f (e x)) ≤ ((Fintype.card Y:ℝ) / Fintype.card X) * average f := by
  classical
  have hc : (Fintype.card Y:ℝ) ≠ 0 := by positivity
  unfold average
  rw [div_mul_div_comm,mul_comm (Fintype.card X:ℝ),mul_div_mul_left _ _ hc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_image he.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hf y)

/-- Bounds for one dilated direction. All parameters may be much larger
than the order of the direction in the ambient group. -/
theorem remove_one [NeZero L] [NeZero H] (hk : 0 < K) (h : (K+1)*L ≤ H)
    (q : G) (f : G → ℝ) :
    power (single (line L ((K:ℤ) • q))) f ^ 2 ≤
      ((H:ℝ)/L)^2 * power (duplicate (line H q)) f := by
  let F := fun p : Fin H × Fin H => average (delta f (diff (line H q) p)) ^ 2
  let P := fun p : Fin L × Fin L => average (delta f (diff (line L ((K:ℤ) • q)) p))
  have hu (u : Fin L) :
      average (fun v => P (u,v)^2) ≤ ((H:ℝ)/L)^2 * average F := by
    have hi := injection_average _ (embedded_injective hk h u) F (fun _ => sq_nonneg _)
    rw [av_prod] at hi
    simp only [F,embedded_diff,average_const,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,
      ← sq,← div_pow] at hi
    exact hi
  rw [single_identity]
  apply (dyadic_jensen 1 P).trans
  change average (fun p => P p^2) ≤ _
  rw [av_prod]
  apply (average_mono hu).trans
  rw [average_const]
  exact mul_le_mul_of_nonneg_left (duplicate_lower _ _) (sq_nonneg _)

/-- Every additional direction majorizes the square of the preceding
power. In particular, we can pad a shorter list with arbitrary directions. -/
theorem power_lower (C : Fin n → S → G) (f : G → ℝ) :
    average f ^ (2^n : ℕ) ≤ power C f := by
  induction n generalizing f with
  | zero => simp only [power_nil,pow_zero,pow_one,le_refl]
  | succ n ih =>
    rw [power_head,freeze,Nat.pow_succ',pow_mul]
    apply (pow_le_pow_left₀ (sq_nonneg _) (single_lower (C 0) f) _).trans
    rw [single_identity]
    apply (dyadic_jensen _ _).trans
    exact average_mono fun _ => ih _ _

end Progressions.BoundedSplit
