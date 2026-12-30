import Progressions.BoundedDirections
import Progressions.RepairedInput

/-! Apply the finite affine estimate to the project's actual
`Repair.Concatenation` at the narrow scales. The fixed directions may depend
on accuracy. The number of directions and the scale exponent do not. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

open Filter
variable {M H T d N s : ℕ} [NeZero N] {a : ℝ}

def reward (s : ℕ) (a : ℝ) := (a^(2^s : ℕ) / 2) ^ (2^depth s : ℕ)

theorem reward_pos (s : ℕ) (ha : 0 < a) : 0 < reward s a := by unfold reward; positivity

def Room (s T H M : ℕ) (a : ℝ) : Prop :=
  2*(T:ℝ)/H ≤ a^(2^s : ℕ)/2 ∧ cost s * stepLoss T M H ≤ reward s a / 2

/-- Choose the label window first, then the required separation of scales.
These choices are uniform in the group and the directions. -/
theorem choose_room (s : ℕ) (ha : 0 < a) :
    ∃ T P : ℕ, 0 < T ∧ 0 < P ∧ ∀ H M : ℕ, P ≤ H → P*H ≤ M → Room s T H M a := by
  have hr : 0 < reward s a / 4 := by have := reward_pos s ha; positivity
  have hc := cost_nonneg s
  obtain ⟨T,hT⟩ := exists_nat_gt (cost s / (reward s a / 4))
  have ht : 0 < (T:ℝ) := lt_of_le_of_lt (by positivity) hT
  have hb : 0 < a^(2^s : ℕ)/2 := by positivity
  obtain ⟨P,hP⟩ := exists_nat_gt (max (2*(T:ℝ)/(a^(2^s : ℕ)/2))
    (cost s * (8 * (T.factorial:ℝ)) / (reward s a/4)))
  obtain ⟨hP₁,hP₂⟩ := max_lt_iff.mp hP
  have hp : 0 < (P:ℝ) := lt_of_le_of_lt (by positivity) hP₁
  refine ⟨T,P,by exact_mod_cast ht,by exact_mod_cast hp,?_⟩
  intro H M hH hM
  have he : (P:ℝ) ≤ H := by exact_mod_cast hH
  have hi : (P:ℝ)*H ≤ M := by exact_mod_cast hM
  have hh := lt_of_lt_of_le hp he
  have hm : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity) hi
  constructor
  · rw [div_le_iff₀ hh,mul_comm _ (H:ℝ)]
    exact (div_le_iff₀ hb).mp (hP₁.le.trans he)
  have h₁ : cost s * (1 / (T:ℝ)) ≤ reward s a / 4 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ ht,mul_comm]
    exact ((div_lt_iff₀ hr).mp hT).le
  have h₂ : cost s * shiftLoss T M H ≤ reward s a / 4 := by
    rw [shiftLoss,← mul_div_assoc,div_le_iff₀ hm,← mul_assoc]
    apply (mul_le_mul_of_nonneg_right ((div_lt_iff₀ hr).mp hP₂).le hh.le).trans
    rw [mul_right_comm,mul_comm ((P:ℝ)*H)]
    exact mul_le_mul_of_nonneg_left hi hr.le
  rw [stepLoss,mul_add]
  linarith

/-- Match the interval convention of (4.2) with the one-based integer samples. -/
theorem sides_power [NeZero s] {I : Type} (q : I → Fin s → Box d N) (i : I)
    (f : Box d N → ℝ) :
    cubeNorm (Dual.shifts M q i) f ^ (2^s : ℕ) = power (sides M (q i)) f := by
  have he : interval M (q i) = sides M (q i) := by
    funext j t
    simp [sides,line,pick,interval,add_smul]
  rw [interval_power,he]

def family (H : ℕ) (A B : Fin s → Box d N) (i : Fin H) := moving A B (pick i)

/-- An unconditional concatenation bound for arbitrary affine directions
in a single label. There is no lower bound on the order of any element. -/
theorem affine_concatenation [NeZero s] [NeZero T] [NeZero H] [NeZero M]
    (ha : 0 < a) (h : Room s T H M a) (A B : Fin s → Box d N) :
    Repair.Concatenation M H (family H A B) (target T A B) a (reward s a / 4) := by
  let : NeZero (width s) := ⟨width_pos.ne'⟩
  intro f hf hbig
  simp_rw [sides_power] at hbig
  rw [sides_power]
  have hs := affine_bound (M := M) (T := T) (H := H) (R := H) A B f hf
  have hp : reward s a ≤ power (sides H (target T A B)) f + cost s * stepLoss T M H := by
    apply le_trans _ hs
    apply pow_le_pow_left₀ (by positivity)
    apply le_max_of_le_left
    unfold family at hbig
    linarith [h.1]
  linarith [h.2,reward_pos s ha]

/-- Scale separation for the narrow windows in the paper. The multiple
`P` can be chosen after the exponent `h` is fixed. -/
theorem narrow_windows (P : ℕ) {h : ℕ} (hh : 2 ≤ h) :
    ∀ᶠ n : ℕ in atTop, P ≤ stepLimit h n ∧ P * stepLimit h n ≤ stepLimit (h^2) n := by
  filter_upwards [log_large (P+1:ℝ)] with n hn
  have hl : 1 ≤ Real.log n := by linarith [Nat.cast_nonneg (α := ℝ) P]
  have hp : (P:ℝ) ≤ Real.log n := by linarith
  constructor
  · apply Nat.le_floor
    exact le_trans (by rw [pow_one]; exact hp : (P:ℝ) ≤ Real.log n^1)
      (pow_le_pow_right₀ hl (by omega : 1 ≤ h))
  · apply Nat.le_floor
    rw [Nat.cast_mul,mul_comm]
    exact (mul_le_mul (Nat.floor_le (by positivity : 0 ≤ Real.log n ^ h)) hp
      (Nat.cast_nonneg _) (by positivity)).trans
        ((pow_succ (Real.log n) h).symm.le.trans
          (pow_le_pow_right₀ hl (by nlinarith : h+1 ≤ h^2)))

theorem narrow_room (s : ℕ) (ha : 0 < a) :
    ∃ T : ℕ, 0 < T ∧ ∀ h : ℕ, 2 ≤ h → ∀ᶠ n : ℕ in atTop,
      0 < stepLimit h n ∧ 0 < stepLimit (h^2) n ∧ Room s T (stepLimit h n) (stepLimit (h^2) n) a := by
  obtain ⟨T,P,ht,hp,hr⟩ := choose_room s ha
  refine ⟨T,ht,?_⟩
  intro h hh
  filter_upwards [narrow_windows P hh] with n hN
  have hh' := hp.trans_le hN.1
  exact ⟨hh',(Nat.mul_pos hp hh').trans_le hN.2,hr _ _ hN.1 hN.2⟩

/-- Fixed `s` and accuracy give a single multiplier `T!` and a strictly
positive threshold, valid eventually for every dimension and coefficient
choice. The number of output sides is independent of the accuracy. -/
theorem narrow_concatenation (s : ℕ) [NeZero s] (ha : 0 < a) :
    ∃ (T : ℕ) (κ : ℝ), 0 < T ∧ 0 < κ ∧ ∀ h : ℕ, 2 ≤ h → ∀ᶠ n : ℕ in atTop,
      ∀ [NeZero n] (d : ℕ) (A B : Fin s → Box d n),
      Repair.Concatenation (stepLimit (h^2) n) (stepLimit h n)
        (family (stepLimit h n) A B) (target T A B) a κ := by
  obtain ⟨T,ht,hroom⟩ := narrow_room s ha
  let : NeZero T := ⟨ht.ne'⟩
  refine ⟨T,reward s a / 4,ht,div_pos (reward_pos s ha) (by norm_num),?_⟩
  intro h hh
  filter_upwards [hroom h hh] with n hn
  let : NeZero (stepLimit h n) := ⟨hn.1.ne'⟩
  let : NeZero (stepLimit (h^2) n) := ⟨hn.2.1.ne'⟩
  intro inst d A B
  exact affine_concatenation ha hn.2.2 A B

/-- Supply the concatenation component of `atCutoff` for this affine family.
The other three components are the same polynomial forms and PET estimates
already required by that definition. -/
theorem affine_atCutoff [NeZero s] [NeZero H] [NeZero M] [NeZero T]
    {k W Y : ℕ} {P : Family d k} {nu : Box d N → ℝ} {θ τ γ : ℝ}
    (ha : 0 < a) (h : Room s T H M a) (A B : Fin s → Box d N)
    (hmix : Forms.Uniform (Dual.mixedShift M H.sqrt (family H A B) (target T A B)) nu γ)
    (horig : cubeTests M (family H A B) nu 4 γ)
    (hvon : Dual.VonNeumann P W M Y (family H A B) nu θ τ) :
    Repair.atCutoff P W M Y N H s (width s) nu θ τ a (reward s a / 4) γ :=
  ⟨Fin H,inferInstance,inferInstance,family H A B,target T A B,
    affine_concatenation ha h A B,hmix,horig,hvon⟩

end Progressions.BoundedSplit
