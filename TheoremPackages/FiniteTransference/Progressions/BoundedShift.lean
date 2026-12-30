import Progressions.BoundedSplitPower
import Progressions.Rebase

/-! Insert a short independent shift into a long multiset, then discard the
old multiset by convolution monotonicity. The cost is uniform in any other
sides of the box. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

variable {G J S U V : Type*} [Fintype G] [AddCommGroup G] [Fintype J] [Fintype S]
  [Fintype U] [Fintype V] {M T R : ℕ}

theorem average_add (f g : U → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  simp only [average,sum_add_distrib,add_div]

theorem average_sub (f g : U → ℝ) :
    average (fun x => f x - g x) = average f - average g := by
  simp only [average,sum_sub_distrib,sub_div]

theorem average_close [Nonempty U] {f g : U → ℝ} {ε : ℝ} (h : ∀ x, |f x - g x| ≤ ε) :
    |average f - average g| ≤ ε := by
  rw [← average_sub]
  exact (abs_average_le_average_abs _).trans ((average_mono h).trans_eq (average_const _))

/-- Approximate invariance against every translate from the inserted side. -/
def Insertable (d : U → G) (q : V → G) (ε : ℝ) : Prop :=
  ∀ (g : G → ℝ), (∀ x, |g x| ≤ 1) → ∀ t,
    |average (fun i => g (d i)) - average (fun i => g (q t + d i))| ≤ ε

theorem square_close {a b ε : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h : |a - b| ≤ ε) :
    a^2 ≤ b^2 + 2*ε := by
  have hs : |a+b| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  rw [← sub_le_iff_le_add',sq_sub_sq]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul hs h (abs_nonneg _) (by norm_num)

omit [Fintype G] in
theorem Insertable.square [Nonempty U] [Nonempty V] {d : U → G} {q : V → G}
    {ε : ℝ} (h : Insertable d q ε) (g : G → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (average (fun i => g (d i)))^2 ≤
      (average (fun p : V × U => g (q p.1 + d p.2)))^2 + 2*ε := by
  apply square_close (abs_average_le_one _ (fun _ => hg _))
    (abs_average_le_one _ (fun _ => hg _))
  rw [av_prod,← average_const (X := V) (average (fun i => g (d i)))]
  exact average_close (h g hg)

/-- Both samples of the distinguished side are smoothed. Jensen removes
the original samples once the independent shift has been inserted. -/
theorem Insertable.replace [Nonempty U] [Nonempty V] {d : U → G} {q : V → G}
    {ε : ℝ} (h : Insertable d q ε) (C : J → S → G) [Nonempty S]
    (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    boxPower (uniformWeight U) d C f ≤ boxPower (uniformWeight V) q C f + 2*ε := by
  classical
  apply le_trans _ (add_le_add_left (boxPower_multiset_convolution_le q d C f) (2*ε))
  rw [power_energy,power_energy]
  simp only [cubeEnergy,directionAverage_uniform]
  rw [← average_const (X := Samples J S) (2*ε),← average_add]
  apply average_mono
  intro t
  rw [← average_const (X := G) (2*ε),← average_add]
  apply average_mono
  intro x
  exact h.square (fun a => cornerProduct f (otherCornerShift C t) (x+a)) (fun a => by
    rw [cornerProduct,abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hf _))

/-- One-based samples, kept as integers for shifts in either direction. -/
def pick (t : Fin T) : ℤ := t.val + 1

theorem shifted_mean [NeZero M] {a : ℤ} {B : ℕ} (ha : a.natAbs ≤ B)
    (g : ℤ → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    |average (fun i : Fin M => g (pick i)) -
      average (fun i : Fin M => g (pick i + a))| ≤ 2*(B:ℝ)/M := by
  have hu : 2*(a.natAbs:ℝ)*1/M ≤ 2*(B:ℝ)/M := by
    rw [mul_one]
    gcongr
  apply le_trans _ hu
  rcases (Int.natAbs_eq_iff (a := a) (n := a.natAbs)).mp rfl with h|h
  · simpa only [Terminal.window_eq,pick,← h] using Terminal.tails (M := M) a.natAbs g hg
  · simpa only [Terminal.window_eq,pick,sub_eq_add_neg,← h] using
      Terminal.translate_back (M := M) a.natAbs g hg

theorem pair_shifted_mean [NeZero M] {a b : ℤ} {B : ℕ}
    (ha : a.natAbs ≤ B) (hb : b.natAbs ≤ B)
    (g : ℤ → ℤ → ℝ) (hg : ∀ x y, |g x y| ≤ 1) :
    |average (fun p : Fin M × Fin M => g (pick p.1) (pick p.2)) -
      average (fun p : Fin M × Fin M => g (pick p.1 + a) (pick p.2 + b))| ≤
        4*(B:ℝ)/M := by
  rw [av_prod,av_prod]
  let F := fun x => average (fun j : Fin M => g x (pick j))
  have hF := shifted_mean (M := M) ha F (fun x => abs_average_le_one _ (fun _ => hg _ _))
  have hG := average_close (fun i : Fin M =>
    shifted_mean (M := M) hb (g (pick i + a)) (hg (pick i + a)))
  exact (abs_sub_le _ (average (fun i : Fin M => F (pick i + a))) _).trans <|
    (add_le_add hF hG).trans_eq (by ring)

/-- The multiset `[1,M] Q`. -/
def line (M : ℕ) (Q : G) (t : Fin M) : G := pick t • Q

omit [Fintype G] [Fintype V] in
/-- Each inserted shift can be absorbed into the two old interval samples
by displacements with absolute value at most `B`. -/
theorem linear_insert [NeZero M] {B : ℕ} (Q : Bool → G) (q : V → G)
    (h : ∀ t, ∃ a b : ℤ, a.natAbs ≤ B ∧ b.natAbs ≤ B ∧ q t = b • Q true - a • Q false) :
    Insertable (difference (fun i => line M (Q i))) q (4*(B:ℝ)/M) := by
  intro g hg t
  obtain ⟨a,b,ha,hb,he⟩ := h t
  have hs := pair_shifted_mean (M := M) ha hb
    (fun x y => g (y • Q true - x • Q false)) (fun _ _ => hg _)
  have hid (x y : ℤ) :
      (y + b) • Q true - (x + a) • Q false = q t + (y • Q true - x • Q false) := by
    rw [he,add_smul,add_smul]
    abel
  simp only [hid] at hs
  exact hs

/-- The signed reciprocal of the gap, cleared by `T!`. -/
theorem gap_coefficient (t : Bool → Fin T) (ht : t true ≠ t false) :
    ∃ c : ℤ, c.natAbs ≤ T.factorial ∧ c * (pick (t true) - pick (t false)) = T.factorial := by
  let d := pick (t true) - pick (t false)
  have hn : d ≠ 0 := by
    unfold d pick
    have h := mt Fin.ext ht
    omega
  have hd : d.natAbs ≤ T := by unfold d pick; omega
  have hdiv : d ∣ (T.factorial:ℤ) := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr hn) hd
  obtain ⟨c,hc⟩ := hdiv
  refine ⟨c,?_,by rw [mul_comm]; exact hc.symm⟩
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  have he := congrArg Int.natAbs hc
  rw [Int.natAbs_natCast,Int.natAbs_mul] at he
  exact he.symm ▸ dvd_mul_left _ _

/-- If the slope vanishes, keep the constant coefficient. -/
def leading (A B : G) : G := by
  classical
  exact if B = 0 then A else B

def fixed (T : ℕ) (A B : G) := (T.factorial:ℤ) • leading A B
def affine (A B : G) (t : ℤ) := A + t • B

theorem pick_bound (t : Fin T) : (pick t).natAbs ≤ T := by unfold pick; omega

omit [Fintype G] in
theorem affine_coefficients (A B : G) (t : Bool → Fin T) (ht : t true ≠ t false) (u : Fin R) :
    ∃ a b : ℤ, a.natAbs ≤ T.factorial * R ∧ b.natAbs ≤ T.factorial * R ∧
      line R (fixed T A B) u =
        b • affine A B (pick (t true)) - a • affine A B (pick (t false)) := by
  classical
  by_cases hB : B = 0
  · refine ⟨0,pick u * T.factorial,by simp,?_,?_⟩
    · rw [Int.natAbs_mul,Int.natAbs_natCast,mul_comm]
      exact Nat.mul_le_mul_left _ (pick_bound u)
    · simp [line,fixed,leading,affine,hB,mul_smul]
  obtain ⟨c,hc,he⟩ := gap_coefficient t ht
  have hb : (pick u * c).natAbs ≤ T.factorial * R := by
    rw [Int.natAbs_mul,mul_comm]
    exact Nat.mul_le_mul hc (pick_bound u)
  refine ⟨pick u * c,pick u * c,hb,hb,?_⟩
  unfold line fixed leading affine
  rw [if_neg hB,← smul_sub,add_sub_add_left_eq_sub,← sub_smul,← mul_smul (pick u * c),
    mul_assoc,he,mul_smul]

/-- Replace the merged affine side by its fixed short direction on every
off-diagonal label pair. No cancellation hypothesis on the group is used. -/
theorem affine_replace [NeZero M] [NeZero R] [Nonempty S] (A B : G)
    (t : Bool → Fin T) (ht : t true ≠ t false) (C : J → S → G)
    (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    boxPower (uniformWeight (Fin M × Fin M))
        (difference (fun b => line M (affine A B (pick (t b))))) C f ≤
      boxPower (uniformWeight (Fin R)) (line R (fixed T A B)) C f +
        8 * (T.factorial:ℝ) * R / M := by
  have h := linear_insert (M := M) (fun b => affine A B (pick (t b)))
    (line R (fixed T A B)) (affine_coefficients A B t ht)
  apply (h.replace C f hf).trans_eq
  rw [Nat.cast_mul]
  ring

end Progressions.BoundedSplit
