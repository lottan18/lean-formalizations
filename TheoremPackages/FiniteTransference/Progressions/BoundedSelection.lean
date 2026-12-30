import Progressions.BoundedCutoff

/-! Choose either coefficient of each affine direction, independently of
the other sides. Constant-coefficient extraction costs an extra factor of
`H+T` in the interval boundary, which fits in the narrow scales. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

variable {G : Type*} [Fintype G] [AddCommGroup G] {s T H M R : ℕ}

def select (b : Bool) (A B : G) := if b then B else A

omit [Fintype G] in
theorem cross_coeff (A B : G) (x y c : ℤ) :
    (-x*c) • affine A B y - (-y*c) • affine A B x = (c * (y-x)) • A := by
  rw [affine,affine,smul_add,smul_add,← mul_smul,← mul_smul (-y*c)]
  rw [show -x*c*y = -y*c*x by ring,add_sub_add_right_eq_sub,← sub_smul]
  congr 1
  ring

omit [Fintype G] in
theorem coefficients (A B : G) (b : Bool) (i : Fin H)
    (t : Bool → Fin T) (ht : t true ≠ t false) (u : Fin R) :
    ∃ x y : ℤ, x.natAbs ≤ (H+T)*(T.factorial*R) ∧ y.natAbs ≤ (H+T)*(T.factorial*R) ∧
      line R ((T.factorial:ℤ) • select b A B) u =
        y • affine A B (pick i + pick (t true)) -
        x • affine A B (pick i + pick (t false)) := by
  obtain ⟨c,hc,he⟩ := gap_coefficient t ht
  let z := pick u * c
  let r := fun j => pick i + pick (t j)
  have hz : z.natAbs ≤ T.factorial * R := by
    unfold z
    rw [Int.natAbs_mul,mul_comm]
    exact Nat.mul_le_mul hc (pick_bound u)
  have hd : z * (r true - r false) = pick u * T.factorial := by
    unfold z r
    rw [add_sub_add_left_eq_sub,mul_assoc,he]
  have hzr (j) : (-r j * z).natAbs ≤ (H+T)*(T.factorial*R) := by
    rw [Int.natAbs_mul,Int.natAbs_neg]
    exact Nat.mul_le_mul ((Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (pick_bound i) (pick_bound _))) hz
  cases b
  · refine ⟨-r true*z,-r false*z,hzr _,hzr _,?_⟩
    change pick u • (T.factorial:ℤ) • A =
      (-r false*z) • affine A B (r true) - (-r true*z) • affine A B (r false)
    rw [cross_coeff,hd,mul_smul]
  · have hz' := hz.trans (Nat.le_mul_of_pos_left _ (by have := i.isLt; omega : 0 < H+T))
    refine ⟨z,z,hz',hz',?_⟩
    change pick u • (T.factorial:ℤ) • B =
      z • affine A B (r true) - z • affine A B (r false)
    rw [← smul_sub,affine,affine,add_sub_add_left_eq_sub,← sub_smul,← mul_smul z,hd,mul_smul]

def selectLoss (H T M R : ℕ) :=
  2 * (4 * (((H+T)*(T.factorial*R) : ℕ) : ℝ) / M) + 1 / (T:ℝ)

theorem selectLoss_nonneg : 0 ≤ selectLoss H T M R := by unfold selectLoss; positivity

def chosen (T : ℕ) (b : Bool) (A B : G) := (T.factorial:ℤ) • select b A B

theorem select_average [NeZero T] [NeZero M] [NeZero R] (A B : G)
    (b : Bool) (i : Fin H) {J S : Type*} [Fintype J] [DecidableEq J] [Fintype S] [Nonempty S]
    (C : (Bool → Fin T) → J → S → G) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    average (fun t : Bool → Fin T => boxPower (uniformWeight (Fin M × Fin M))
      (difference (fun j => line M (affine A B (pick i + pick (t j))))) (C t) f) ≤
    average (fun t => boxPower (uniformWeight (Fin R))
      (line R (chosen T b A B)) (C t) f) + selectLoss H T M R := by
  rw [selectLoss,← diagonal,← average_const (X := Bool → Fin T)
    (2 * (4 * (((H+T)*(T.factorial*R) : ℕ) : ℝ) / M)),← average_add,← average_add]
  apply average_mono
  intro t
  by_cases h : t true = t false
  · rw [if_pos h]
    apply (box_bounded _ _ _ hf).trans
    apply le_trans _ (le_add_of_nonneg_left (boxPower_nonneg _ _ _ _))
    exact le_add_of_nonneg_left (by positivity)
  rw [if_neg h,add_zero]
  exact (linear_insert (M := M) (fun j => affine A B (pick i + pick (t j)))
    (line R (chosen T b A B)) (coefficients A B b i t h)).replace (C t) f hf

def output (T : ℕ) (b : Fin s → Bool) (A B : Fin s → G) (j : Fin (width s)) :=
  chosen T (b (index s j)) (A (index s j)) (B (index s j))

theorem output_cons (A B : Fin (s+1) → G) (b : Fin (s+1) → Bool) (f : G → ℝ) :
    power (sides R (output T b A B)) f =
    power (prepend (line R (chosen T (b 0) (A 0) (B 0))) (copies (fun _ =>
      sides R (output T (fun j : Fin s => b j.succ) (fun j => A j.succ) (fun j => B j.succ)))))
      f := by
  rw [← power_reindex (enumerate s)]
  congr 1
  funext j
  cases j <;> simp [sides,prepend,output,copies,index_first,index_copy]

/-- For each side choose the constant or the linear coefficient. -/
theorem select_transfer [NeZero T] [NeZero M] [NeZero R] (i : Fin H)
    (A B : Fin s → G) (b : Fin s → Bool) :
    Transfers (fun t : Fin T => sides M (moving A B (pick i + pick t)))
      (sides R (output T b A B)) (depth s) (cost s * selectLoss H T M R) := by
  induction s with
  | zero =>
    intro f hf
    change (average (fun t : Fin T =>
      power (sides M (moving A B (pick i + pick t))) f)) ^ (2^(depth 0) : ℕ) ≤
        power (sides R (s := 0) (output T b A B)) f + _
    simp only [power_nil,average_const,depth,cost,pow_zero,pow_one,zero_mul,add_zero,le_refl]
  | succ s ih =>
    intro f hf
    let A' := fun j : Fin s => A j.succ
    let B' := fun j : Fin s => B j.succ
    let b' := fun j : Fin s => b j.succ
    let C := fun t : Fin T => sides M (moving A' B' (pick i + pick t))
    let P := fun t : Fin T => line M (affine (A 0) (B 0) (pick i + pick t))
    let Q := line R (chosen T (b 0) (A 0) (B 0))
    have h := (ih A' B' b').cons_of (mul_nonneg (cost_nonneg s) selectLoss_nonneg)
      P Q _ selectLoss_nonneg (fun g hg =>
        (split P C g hg).trans (select_average (A 0) (B 0) (b 0) i _ g hg)) f hf
    rw [Fintype.card_fin] at h
    rw [output_cons,depth,cost,add_mul,mul_assoc]
    simp_rw [power_cons (M := M) (s := s)]
    exact h

theorem select_bound [NeZero T] [NeZero H] [NeZero M] [NeZero R] [NeZero s]
    (A B : Fin s → G) (b : Fin s → Bool) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (max (average (fun i : Fin H => power (sides M (moving A B (pick i))) f) -
      2*(T:ℝ)/H) 0) ^ (2^depth s : ℕ) ≤
    power (sides R (output T b A B)) f + cost s * selectLoss H T M R := by
  let F := fun h => power (sides M (moving A B h)) f
  apply (smooth_parameter (H := H) (T := T) F
    (fun _ => power_nonneg _ _) (fun _ => (le_abs_self _).trans (abs_power_le_one _ _ hf))
    (depth s)).trans
  let Z := power (sides R (output T b A B)) f + cost s * selectLoss H T M R
  apply le_trans _ (average_const (X := Fin H) Z).le
  exact average_mono fun i => select_transfer i A B b f hf

theorem selectLoss_small [NeZero T] [NeZero H] [NeZero M]
    (ht : T ≤ H) (hh : 16*T.factorial*T ≤ H) (hm : H^2 * R ≤ M) :
    selectLoss H T M R ≤ 2 / (T:ℝ) := by
  have hh' : 16*(T.factorial:ℝ)*T ≤ H := by exact_mod_cast hh
  have hht : (T:ℝ) ≤ H := by exact_mod_cast ht
  have hm' : (H:ℝ)^2*R ≤ M := by exact_mod_cast hm
  have hm0 := NeZero.pos M
  have ht0 := NeZero.pos T
  have hp : 2 * (4 * (((H+T)*(T.factorial*R) : ℕ) : ℝ) / M) ≤ 1 / (T:ℝ) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    push_cast
    apply le_trans _ hm'
    calc
      _ ≤ 2 * (4 * (((H:ℝ)+H)*(T.factorial*R))) * T := by gcongr
      _ = 16*(T.factorial:ℝ)*T * H * R := by ring
      _ ≤ (H:ℝ)^2 * R := by rw [sq]; gcongr
  unfold selectLoss
  exact (add_le_add_left hp _).trans_eq (by ring)

/-- Lower bounds propagate even after averaging over auxiliary labels.
The threshold and the multiplier do not depend on these labels. -/
theorem select_many (s : ℕ) [NeZero s] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (T P : ℕ) (η : ℝ), 0 < T ∧ 0 < P ∧ 0 < η ∧
    ∀ H M R : ℕ, ∀ [NeZero M] [NeZero R], P ≤ H → H^2 * R ≤ M →
    ∀ {X G : Type} [Fintype X] [Nonempty X] [Fintype G] [AddCommGroup G]
      (A B : X → Fin s → G) (b : Fin s → Bool) (f : G → ℝ), (∀ x, |f x| ≤ 1) →
      δ ≤ average (fun x => average (fun i : Fin H =>
        power (sides M (moving (A x) (B x) (pick i))) f)) →
      η ≤ average (fun x => power (sides R (output T b (A x) (B x))) f) := by
  let η := (δ/2)^(2^depth s : ℕ)/2
  have hη : 0 < η := by unfold η; positivity
  have hc := cost_nonneg s
  obtain ⟨T,hT⟩ := exists_nat_gt (cost s * 2 / η)
  have ht : 0 < (T:ℝ) := lt_of_le_of_lt (by positivity) hT
  have ht' : 0 < T := by exact_mod_cast ht
  let : NeZero T := ⟨ht'.ne'⟩
  obtain ⟨P,hP⟩ := exists_nat_gt (2 * (T:ℝ) / (δ/2))
  refine ⟨T, max P (max T (16*T.factorial*T)),η,ht',?_,hη,?_⟩
  · exact ht'.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  intro H M R instM instR hh hm X G instX neX instG addG A B b f hf hav
  obtain ⟨hp,htH,hH⟩ := (max_le_iff.mp hh).imp_right max_le_iff.mp
  have hHp := ht'.trans_le htH
  let : NeZero H := ⟨hHp.ne'⟩
  have hsmall : 2*(T:ℝ)/H ≤ δ/2 := by
    rw [div_le_iff₀ (by positivity),mul_comm (δ/2)]
    exact (div_le_iff₀ (by positivity)).mp (hP.le.trans (Nat.cast_le.mpr hp))
  have hloss : cost s * selectLoss H T M R ≤ η := by
    apply (mul_le_mul_of_nonneg_left (selectLoss_small htH hH hm) hc).trans
    rw [← mul_div_assoc,div_le_iff₀ ht,mul_comm η]
    exact ((div_lt_iff₀ hη).mp hT).le
  let X₁ := fun x => average (fun i : Fin H =>
    power (sides M (moving (A x) (B x) (pick i))) f)
  let X₂ := fun x => power (sides R (output T b (A x) (B x))) f
  have hx : δ/2 ≤ average (fun x => max (X₁ x - 2*(T:ℝ)/H) 0) := by
    apply le_trans _ (average_mono fun x => le_max_left (X₁ x - 2*(T:ℝ)/H) 0)
    rw [average_sub,average_const]
    change δ ≤ average X₁ at hav
    linarith
  have hp' : (δ/2)^(2^depth s : ℕ) ≤ average X₂ + cost s * selectLoss H T M R := by
    apply (pow_le_pow_left₀ (by positivity) hx _).trans
    apply (dyadic_jensen _ _).trans
    rw [← average_const (X := X) (cost s * selectLoss H T M R),← average_add]
    exact average_mono fun x => select_bound (A x) (B x) b f hf
  change η ≤ average X₂
  unfold η at *
  linarith

end Progressions.BoundedSplit
