import Progressions.Earlier.CoherentBoxModels
import Progressions.Earlier.KernelApproximation

/-!
# Concrete finite rerooted densification

The rerooted dual and the induction below are finite sums with fixed vertex
inputs. The analytic boundary consists of the literal mixed GCS inequality
TZ2016 (1.6), the doubled-direction majorant estimate in Proposition 3.3,
and the rerooted fourth moment in Lemma 3.8. Their concrete use is kept
separate from the new coherent-model induction.
-/

namespace PrimeLattice.CoherentDensification

open scoped BigOperators
open IndependentBases TerminalBoxes BoxDuals CoherentBoxModels

noncomputable section

section Rerooting

variable {G V T : Type*} [Fintype G] [AddCommGroup G] [Fintype V] [DecidableEq V]
  [Fintype T]

def cubeForm (shift : T → V → G) (F : V → G → ℝ) : ℝ :=
  average (fun t ↦ average (fun x ↦ ∏ v, F v (x + shift t v)))

def rerootedDual (shift : T → V → G) (v : V) (F : V → G → ℝ) (x : G) : ℝ :=
  average (fun t ↦ ∏ u ∈ Finset.univ.erase v,
    F u (x + (shift t u - shift t v)))

theorem pairing_rerooted_eq_cube (shift : T → V → G) (v : V) (F : V → G → ℝ) :
    average (fun x ↦ F v x * rerootedDual shift v F x) = cubeForm shift F := by
  classical
  unfold rerootedDual cubeForm
  simp only [← average_const_mul]
  rw [average_comm]
  congr 1
  funext t
  let H : G → ℝ := fun x ↦ ∏ u, F u (x + shift t u)
  have heq : (fun x ↦ F v x * ∏ u ∈ Finset.univ.erase v,
      F u (x + (shift t u - shift t v))) = fun x ↦ H (x - shift t v) := by
    funext x
    dsimp [H]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    simp only [sub_add_cancel]
    congr 1
    apply Finset.prod_congr rfl
    intro u hu
    congr 1
    abel
  rw [heq]
  exact average_equiv (Equiv.subRight (shift t v)) H

omit [Fintype G] in
theorem rerootedDual_congr (shift : T → V → G) (v : V) (F F' : V → G → ℝ)
    (hF : ∀ u, u ≠ v → F u = F' u) : rerootedDual shift v F = rerootedDual shift v F' := by
  funext x
  unfold rerootedDual
  congr 1
  funext t
  apply Finset.prod_congr rfl
  intro u hu
  rw [hF u (Finset.mem_erase.mp hu).1]

theorem cubeForm_update_eq_pairing (shift : T → V → G) (v : V)
    (F : V → G → ℝ) (g : G → ℝ) :
    cubeForm shift (Function.update F v g) =
      average (fun x ↦ g x * rerootedDual shift v F x) := by
  rw [← pairing_rerooted_eq_cube shift v]
  have heq : rerootedDual shift v (Function.update F v g) = rerootedDual shift v F :=
    rerootedDual_congr shift v _ F (fun u hu ↦ Function.update_of_ne hu _ _)
  simp only [Function.update_self, heq]

omit [Fintype G] in
theorem rerootedDual_abs_le (shift : T → V → G) (v : V)
    (F H : V → G → ℝ) (hF : ∀ u, u ≠ v → ∀ x, |F u x| ≤ H u x)
    (x : G) : |rerootedDual shift v F x| ≤ rerootedDual shift v H x := by
  apply (abs_average_le_average_abs _).trans
  apply average_mono
  intro t
  rw [Finset.abs_prod]
  apply Finset.prod_le_prod
  · intro u hu
    exact abs_nonneg _
  · intro u hu
    exact hF u (Finset.mem_erase.mp hu).1 _

/-- Squaring introduces exactly two independent parameter blocks. -/
theorem rerooted_square_expansion (shift : T → V → G) (v : V)
    (F : V → G → ℝ) (ν : G → ℝ) :
    average (fun x ↦ (ν x - 1) * rerootedDual shift v F x ^ 2) =
      average (fun t ↦ average (fun t' ↦ average (fun x ↦ (ν x - 1) *
        (∏ u ∈ Finset.univ.erase v, F u (x + (shift t u - shift t v))) *
        (∏ u ∈ Finset.univ.erase v, F u (x + (shift t' u - shift t' v)))))) := by
  unfold rerootedDual
  simp only [square_average, ← average_const_mul]
  rw [average_comm]
  congr 1
  funext t
  rw [average_comm]
  congr 1
  funext t'
  congr 1
  funext x
  ring

end Rerooting

theorem average_square_le_cutoff {G : Type*} [Fintype G]
    (F : G → ℝ) (M : ℝ) (hM : 0 < M) :
    average (fun x ↦ F x ^ 2) ≤
      M * average (fun x ↦ |F x|) + average (fun x ↦ F x ^ 4) / M ^ 2 := by
  have hp (x : G) : F x ^ 2 ≤ M * |F x| + F x ^ 4 / M ^ 2 := by
    have hsq : F x ^ 2 = |F x| ^ 2 := (sq_abs _).symm
    by_cases hx : |F x| ≤ M
    · have hfirst : F x ^ 2 ≤ M * |F x| := by
        rw [hsq]
        nlinarith [abs_nonneg (F x)]
      exact hfirst.trans (le_add_of_nonneg_right (by positivity))
    · have hlarge : M ≤ |F x| := (lt_of_not_ge hx).le
      have hsecond : F x ^ 2 ≤ F x ^ 4 / M ^ 2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hM)).mpr
        have hm : M ^ 2 ≤ F x ^ 2 := by nlinarith [abs_nonneg (F x), sq_abs (F x)]
        nlinarith [mul_nonneg (sq_nonneg (F x)) (sub_nonneg.mpr hm)]
      exact hsecond.trans (le_add_of_nonneg_left (mul_nonneg hM.le (abs_nonneg _)))
  calc
    _ ≤ average (fun x ↦ M * |F x| + F x ^ 4 / M ^ 2) := average_mono hp
    _ = _ := by
      unfold average
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      ring

theorem weighted_average_pairing_sq_le {G : Type*} [Fintype G]
    (ν g F : G → ℝ) (hν : ∀ x, 0 ≤ ν x) (hg : ∀ x, |g x| ≤ ν x) :
    (average (fun x ↦ g x * F x)) ^ 2 ≤
      average ν * average (fun x ↦ ν x * F x ^ 2) := by
  have habs : |average (fun x ↦ g x * F x)| ≤ average (fun x ↦ ν x * |F x|) := by
    apply (abs_average_le_average_abs _).trans
    apply average_mono
    intro x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _)
  have hcs := weighted_cauchy_schwarz (fun x ↦ uniformWeight G x * ν x)
    (fun x ↦ mul_nonneg (uniformWeight_nonneg x) (hν x)) (fun _ ↦ 1) (fun x ↦ |F x|)
  simp only [mul_one, one_pow, sq_abs] at hcs
  have heq (H : G → ℝ) : (∑ x, uniformWeight G x * ν x * H x) =
      average (fun x ↦ ν x * H x) := by
    rw [← uniform_sum_eq_average]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [heq, heq, uniform_sum_eq_average] at hcs
  have hn : 0 ≤ average (fun x ↦ ν x * |F x|) :=
    average_nonneg _ (fun x ↦ mul_nonneg (hν x) (abs_nonneg _))
  nlinarith [sq_abs (average (fun x ↦ g x * F x)),
    abs_nonneg (average (fun x ↦ g x * F x))]

/-- One quantitative densification step. The only analytic quantities here
are the actual weighted-square cancellation and the actual fourth moment. -/
theorem rerooted_densification_step {G : Type*} [Fintype G]
    (ν g F : G → ℝ) (mass cancellation fourth previous cutoff next : ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hg : ∀ x, |g x| ≤ ν x)
    (hmass : average ν ≤ mass) (hcutoff : 0 < cutoff) (hnext : 0 ≤ next)
    (hcancel : |average (fun x ↦ (ν x - 1) * F x ^ 2)| ≤ cancellation)
    (hfourth : average (fun x ↦ F x ^ 4) ≤ fourth)
    (hprevious : average (fun x ↦ |F x|) ≤ previous)
    (hbudget : mass * (cancellation + cutoff * previous + fourth / cutoff ^ 2) ≤ next ^ 2) :
    |average (fun x ↦ g x * F x)| ≤ next := by
  have hweighted : average (fun x ↦ ν x * F x ^ 2) ≤
      cancellation + cutoff * previous + fourth / cutoff ^ 2 := by
    have heq : average (fun x ↦ ν x * F x ^ 2) =
        average (fun x ↦ (ν x - 1) * F x ^ 2) + average (fun x ↦ F x ^ 2) := by
      unfold average
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      ring
    rw [heq]
    have h2 := average_square_le_cutoff F cutoff hcutoff
    have hc := (le_abs_self _).trans hcancel
    have hp := mul_le_mul_of_nonneg_left hprevious hcutoff.le
    have hf := div_le_div_of_nonneg_right hfourth (sq_nonneg cutoff)
    linarith
  have hnorm : 0 ≤ average (fun x ↦ ν x * F x ^ 2) :=
    average_nonneg _ (fun x ↦ mul_nonneg (hν x) (sq_nonneg _))
  have hm0 : 0 ≤ mass := (average_nonneg ν hν).trans hmass
  have hs := weighted_average_pairing_sq_le ν g F hν hg
  have hfinal := (mul_le_mul_of_nonneg_right hmass hnorm).trans
    (mul_le_mul_of_nonneg_left hweighted hm0)
  nlinarith [sq_abs (average (fun x ↦ g x * F x))]

def signTest (F : G → ℝ) (x : G) : ℝ := if 0 ≤ F x then 1 else -1

theorem signTest_abs_le_one (F : G → ℝ) (x : G) : |signTest F x| ≤ 1 := by
  unfold signTest
  split <;> norm_num

theorem signTest_mul (F : G → ℝ) (x : G) : signTest F x * F x = |F x| := by
  unfold signTest
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

section FiniteInduction

variable {G V T : Type*} [Fintype G] [AddCommGroup G] [Fintype V] [DecidableEq V]
  [Fintype T]

/-- A mask records exactly which nonroot vertices use the majorant bound. -/
def MaskedTuple (root : V) (ν h : G → ℝ) (S : Finset V) (F : V → G → ℝ) : Prop :=
  F root = h ∧ ∀ u, u ≠ root → ∀ x, |F u x| ≤ if u ∈ S then ν x else 1

omit [Fintype G] [AddCommGroup G] [Fintype V] in
theorem maskedTuple_domination (root : V) (ν h : G → ℝ) (B : ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hB : 1 ≤ B) (hh : ∀ x, |h x| ≤ B * (ν x + 1))
    (S : Finset V) (F : V → G → ℝ) (hF : MaskedTuple root ν h S F) :
    ∀ u x, |F u x| ≤ B * (ν x + 1) := by
  intro u x
  by_cases hu : u = root
  · subst u
    rw [hF.1]
    exact hh x
  · have hFu := hF.2 u hu x
    have hmajor : ν x + 1 ≤ B * (ν x + 1) := by
      nlinarith [hν x]
    apply le_trans _ hmajor
    split_ifs at hFu <;> linarith [hν x]

/-- Finite rerooted induction. Every bounded replacement is an actual fixed
vertex function, and every remaining weighted-square/fourth-moment quantity
is the explicitly defined rerooted dual. The concrete source bridge below
supplies these moment hypotheses from doubled cubes and the published inputs. -/
theorem finite_rerooted_induction
    (shift : T → V → G) (root : V) (ν h : G → ℝ)
    (B mass cancellation fourth : ℝ) (error cutoff : ℕ → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (hB : 1 ≤ B) (hh : ∀ x, |h x| ≤ B * (ν x + 1))
    (hmass : average ν ≤ mass) (herror : ∀ n, 0 ≤ error n) (hcutoff : ∀ n, 0 < cutoff n)
    (hbudget : ∀ n, n < Fintype.card V →
      mass * (cancellation + cutoff n * error n + fourth / cutoff n ^ 2) ≤
      error (n + 1) ^ 2)
    (hbase : ∀ F : V → G → ℝ, MaskedTuple root ν h ∅ F → |cubeForm shift F| ≤ error 0)
    (hcancel : ∀ v, v ≠ root → ∀ F : V → G → ℝ,
      (∀ u x, |F u x| ≤ B * (ν x + 1)) →
      |average (fun x ↦ (ν x - 1) * rerootedDual shift v F x ^ 2)| ≤ cancellation)
    (hfourth : ∀ v, v ≠ root → ∀ F : V → G → ℝ,
      (∀ u x, |F u x| ≤ B * (ν x + 1)) →
      average (fun x ↦ rerootedDual shift v F x ^ 4) ≤ fourth) :
    ∀ S : Finset V, root ∉ S → ∀ F : V → G → ℝ,
      MaskedTuple root ν h S F → |cubeForm shift F| ≤ error S.card := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro hroot F hF
    simpa using hbase F hF
  | @insert v S hv ih =>
    intro hroot F hF
    have hvroot : v ≠ root := by
      intro heq
      exact hroot (by simp [heq])
    have hrootS : root ∉ S := fun h ↦ hroot (Finset.mem_insert_of_mem h)
    let dual := rerootedDual shift v F
    let replacement := Function.update F v (signTest dual)
    have hreplacement : MaskedTuple root ν h S replacement := by
      constructor
      · change Function.update F v (signTest dual) root = h
        rw [Function.update_of_ne hvroot.symm]
        exact hF.1
      · intro u hu x
        by_cases huv : u = v
        · subst u
          simp only [replacement, Function.update_self, hv, ↓reduceIte]
          exact signTest_abs_le_one dual x
        · have hh' := hF.2 u hu x
          simpa only [replacement, Function.update_of_ne huv, Finset.mem_insert,
            huv, false_or] using hh'
    have hprev := ih hrootS replacement hreplacement
    have hdual : average (fun x ↦ |dual x|) ≤ error S.card := by
      have hid : cubeForm shift replacement = average (fun x ↦ |dual x|) := by
        rw [show replacement = Function.update F v (signTest dual) from rfl,
          cubeForm_update_eq_pairing]
        congr 1
        funext x
        exact signTest_mul dual x
      rw [hid, abs_of_nonneg (average_nonneg _ (fun x ↦ abs_nonneg _))] at hprev
      exact hprev
    have hdom := maskedTuple_domination root ν h B hν hB hh (insert v S) F hF
    have hg : ∀ x, |F v x| ≤ ν x := by
      intro x
      simpa only [Finset.mem_insert_self, ↓reduceIte] using hF.2 v hvroot x
    rw [Finset.card_insert_of_notMem hv, ← pairing_rerooted_eq_cube shift v]
    exact rerooted_densification_step ν (F v) dual mass cancellation fourth
      (error S.card) (cutoff S.card) (error (S.card + 1)) hν hg hmass (hcutoff S.card)
      (herror (S.card + 1)) (hcancel v hvroot F hdom) (hfourth v hvroot F hdom)
      hdual (hbudget S.card (by
        have hle : (insert v S).card ≤ Fintype.card V := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem hv] at hle
        omega))

end FiniteInduction

section DoubledCube

variable {G V T : Type*} [Fintype G] [AddCommGroup G] [Fintype V] [DecidableEq V]
  [Fintype T]

theorem average_prod_type {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    average f = average (fun a ↦ average (fun b ↦ f (a, b))) := by
  unfold average
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

def doubledTuple (v : V) (f : G → ℝ) (F : V → G → ℝ) (u : V × V) : G → ℝ :=
  if u.2 = v then (if u.1 = v then f else F u.1)
  else if u.1 = v then F u.2 else fun _ ↦ 1

def doubledShift (shift : T → V → G) (t : T × T) (u : V × V) : G :=
  shift t.1 u.1 + shift t.2 u.2

omit [Fintype G] [AddCommGroup G] [Fintype V] in
theorem doubledTuple_root (v : V) (f : G → ℝ) (F : V → G → ℝ) :
    doubledTuple v f F (v, v) = f := by simp [doubledTuple]

omit [Fintype G] [Fintype T] in
theorem doubledTuple_product (shift : T → V → G) (v : V) (f : G → ℝ)
    (F : V → G → ℝ) (t t' : T) (x : G) :
    (∏ u : V × V, doubledTuple v f F u
      (x + (doubledShift shift (t, t') u - doubledShift shift (t, t') (v, v)))) =
      f x * (∏ u ∈ Finset.univ.erase v, F u (x + (shift t u - shift t v))) *
        ∏ u ∈ Finset.univ.erase v, F u (x + (shift t' u - shift t' v)) := by
  classical
  have hoff (a : V) (ha : a ≠ v) :
      (∏ b, doubledTuple v f F (a, b)
        (x + (doubledShift shift (t, t') (a, b) - doubledShift shift (t, t') (v, v)))) =
      F a (x + (shift t a - shift t v)) := by
    rw [Finset.prod_eq_single v]
    · simp [doubledTuple, ha, doubledShift]
    · intro b hb hbv
      simp [doubledTuple, ha, hbv]
    · simp
  have hon :
      (∏ b, doubledTuple v f F (v, b)
        (x + (doubledShift shift (t, t') (v, b) - doubledShift shift (t, t') (v, v)))) =
      f x * ∏ b ∈ Finset.univ.erase v, F b (x + (shift t' b - shift t' v)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
    simp only [doubledTuple, ↓reduceIte, doubledShift, sub_self, add_zero]
    congr 1
    apply Finset.prod_congr rfl
    intro b hb
    simp only [(Finset.mem_erase.mp hb).1, ↓reduceIte]
    congr 1
    abel
  rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), hon]
  have heq : (∏ a ∈ Finset.univ.erase v, ∏ b, doubledTuple v f F (a, b)
      (x + (doubledShift shift (t, t') (a, b) - doubledShift shift (t, t') (v, v)))) =
      ∏ a ∈ Finset.univ.erase v, F a (x + (shift t a - shift t v)) := by
    apply Finset.prod_congr rfl
    intro a ha
    exact hoff a (Finset.mem_erase.mp ha).1
  rw [heq]
  ring

omit [DecidableEq V] in
theorem average_rooted_cube_eq (shift : V → G) (v : V) (F : V → G → ℝ) :
    average (fun x ↦ ∏ u, F u (x + (shift u - shift v))) =
      average (fun x ↦ ∏ u, F u (x + shift u)) := by
  have heq : (fun x ↦ ∏ u, F u (x + (shift u - shift v))) =
      fun x ↦ ∏ u, F u ((x - shift v) + shift u) := by
    funext x
    apply Finset.prod_congr rfl
    intro u hu
    congr 1
    abel
  rw [heq]
  exact average_equiv (Equiv.subRight (shift v)) (fun x ↦ ∏ u, F u (x + shift u))

/-- The weighted square is precisely one doubled cube, with the majorant
residual at `(v,v)`, the two off-root axes carrying the original inputs,
and all other vertices equal to one. -/
theorem weighted_square_eq_doubled_cube (shift : T → V → G) (v : V)
    (F : V → G → ℝ) (ν : G → ℝ) :
    average (fun x ↦ (ν x - 1) * rerootedDual shift v F x ^ 2) =
      cubeForm (doubledShift shift) (doubledTuple v (fun x ↦ ν x - 1) F) := by
  rw [rerooted_square_expansion]
  unfold cubeForm
  rw [average_prod_type]
  congr 1
  funext t
  congr 1
  funext t'
  rw [← average_rooted_cube_eq _ (v, v)]
  congr 1
  funext x
  exact (doubledTuple_product shift v (fun x ↦ ν x - 1) F t t' x).symm

end DoubledCube

section CubeNorm

variable {G V T : Type*} [Fintype G] [AddCommGroup G] [Fintype V] [Fintype T]

/-- Absolute values make the finite formula total; on the concrete multiset
cubes below the diagonal cube power is nonnegative, so this is the usual box norm. -/
def cubeNorm (shift : T → V → G) (f : G → ℝ) : ℝ :=
  |cubeForm shift (fun _ ↦ f)| ^ ((Fintype.card V : ℝ)⁻¹)

theorem cubeNorm_nonneg (shift : T → V → G) (f : G → ℝ) : 0 ≤ cubeNorm shift f :=
  Real.rpow_nonneg (abs_nonneg _) _

theorem cubeForm_nonneg (shift : T → V → G) (F : V → G → ℝ)
    (hF : ∀ u x, 0 ≤ F u x) : 0 ≤ cubeForm shift F :=
  average_nonneg _ (fun _ ↦ average_nonneg _
    (fun _ ↦ Finset.prod_nonneg (fun u _ ↦ hF u _)))

theorem cubeNorm_mono_abs (shift : T → V → G) (f g : G → ℝ)
    (hfg : ∀ x, |f x| ≤ g x) : cubeNorm shift f ≤ cubeNorm shift g := by
  have hg : ∀ x, 0 ≤ g x := fun x ↦ (abs_nonneg _).trans (hfg x)
  have hcube : |cubeForm shift (fun _ ↦ f)| ≤ cubeForm shift (fun _ ↦ g) := by
    apply (abs_average_le_average_abs _).trans
    apply average_mono
    intro t
    apply (abs_average_le_average_abs _).trans
    apply average_mono
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ hfg _)
  unfold cubeNorm
  rw [abs_of_nonneg (cubeForm_nonneg shift (fun _ ↦ g) (fun _ ↦ hg))]
  exact Real.rpow_le_rpow (abs_nonneg _) hcube (by positivity)

theorem cubeForm_mul_constant (shift : T → V → G) (F : V → G → ℝ) (B : ℝ) :
    cubeForm shift (fun u x ↦ B * F u x) = B ^ Fintype.card V * cubeForm shift F := by
  unfold cubeForm
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    average_const_mul]

theorem cubeNorm_mul_constant [Nonempty V] (shift : T → V → G) (f : G → ℝ)
    (B : ℝ) (hB : 0 ≤ B) : cubeNorm shift (fun x ↦ B * f x) = B * cubeNorm shift f := by
  have hk : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold cubeNorm
  rw [cubeForm_mul_constant, abs_mul, abs_of_nonneg (pow_nonneg hB _),
    Real.mul_rpow (pow_nonneg hB _) (abs_nonneg _)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hB, mul_inv_cancel₀ hk, Real.rpow_one]

theorem cubeNorm_one [Nonempty T] [Nonempty V] (shift : T → V → G) :
    cubeNorm shift (fun _ ↦ 1) = 1 := by
  simp [cubeNorm, cubeForm, average_const]

theorem cubeNorm_domination [Nonempty V] (shift : T → V → G) (f ν : G → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B * (ν x + 1)) :
    cubeNorm shift f ≤ B * cubeNorm shift (fun x ↦ ν x + 1) := by
  rw [← cubeNorm_mul_constant shift (fun x ↦ ν x + 1) B hB]
  exact cubeNorm_mono_abs shift f _ hf

end CubeNorm

section FourthMoment

variable {G V T : Type*} [Fintype G] [AddCommGroup G] [Fintype V] [DecidableEq V]
  [Fintype T]

omit [Fintype G] in
theorem rerootedDual_mul_constant (shift : T → V → G) (v : V)
    (F : V → G → ℝ) (B : ℝ) (x : G) :
    rerootedDual shift v (fun u y ↦ B * F u y) x =
      B ^ (Fintype.card V - 1) * rerootedDual shift v F x := by
  unfold rerootedDual
  simp only [Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, average_const_mul]

/-- Literal Lemma 3.8's rerooted product majorant controls every tuple used
in the coherent induction, with an explicit cap-dependent constant. -/
theorem fourth_moment_from_product_majorant (shift : T → V → G) (v : V)
    (ν : G → ℝ) (F : V → G → ℝ) (B C : ℝ) (_hB : 0 ≤ B)
    (hF : ∀ u x, |F u x| ≤ B * (ν x + 1))
    (hTZ38 : average (fun x ↦ rerootedDual shift v (fun _ y ↦ ν y + 1) x ^ 4) ≤ C) :
    average (fun x ↦ rerootedDual shift v F x ^ 4) ≤
      (B ^ (Fintype.card V - 1)) ^ 4 * C := by
  have hpoint (x : G) : rerootedDual shift v F x ^ 4 ≤
      (B ^ (Fintype.card V - 1)) ^ 4 *
        rerootedDual shift v (fun _ y ↦ ν y + 1) x ^ 4 := by
    have ha := rerootedDual_abs_le shift v F (fun _ y ↦ B * (ν y + 1))
      (fun u _ ↦ hF u) x
    rw [rerootedDual_mul_constant shift v (fun _ y ↦ ν y + 1) B x] at ha
    have hh := pow_le_pow_left₀ (abs_nonneg _) ha 4
    rw [show |rerootedDual shift v F x| ^ 4 = rerootedDual shift v F x ^ 4 by
      exact (by decide : Even (4 : ℕ)).pow_abs _, mul_pow] at hh
    exact hh
  calc
    _ ≤ average (fun x ↦ (B ^ (Fintype.card V - 1)) ^ 4 *
        rerootedDual shift v (fun _ y ↦ ν y + 1) x ^ 4) := average_mono hpoint
    _ = (B ^ (Fintype.card V - 1)) ^ 4 *
        average (fun x ↦ rerootedDual shift v (fun _ y ↦ ν y + 1) x ^ 4) := average_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hTZ38 (by positivity)

end FourthMoment

theorem small_power_envelope (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    a * (a + 2) ^ n ≤ (3 : ℝ) ^ n * (a + a ^ (n + 1)) := by
  by_cases hsmall : a ≤ 1
  · have hp : (a + 2) ^ n ≤ (3 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have hh := mul_le_mul_of_nonneg_left hp ha
    have hn : 0 ≤ a ^ (n + 1) := pow_nonneg ha _
    nlinarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) n) hn]
  · have hlarge : 1 ≤ a := (lt_of_not_ge hsmall).le
    have hp : (a + 2) ^ n ≤ (3 * a) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    have hh := mul_le_mul_of_nonneg_left hp ha
    rw [mul_pow] at hh
    have hn : 0 ≤ (3 : ℝ) ^ n * a := mul_nonneg (by positivity) ha
    rw [pow_succ]
    nlinarith only [hh, hn]

section GCSBound

variable {G V T : Type*} [Fintype G] [AddCommGroup G] [Fintype V] [DecidableEq V]
  [Fintype T] [Nonempty T]

omit [Nonempty T] in
/-- Apply the literal mixed GCS inequality to the *proved* doubled tuple.
Only its distinguished corner uses ν−1. All other corners are bounded by
the common majorant; the cap never depends on the number of colors. -/
theorem doubled_cube_bound_of_gcs
    (shift : T → (V × V) → G) (v : V) (ν : G → ℝ) (F : V → G → ℝ)
    (B : ℝ) (hB : 1 ≤ B) (hν : ∀ x, 0 ≤ ν x)
    (hF : ∀ u x, |F u x| ≤ B * (ν x + 1))
    (hGCS : ∀ H : (V × V) → G → ℝ,
      |cubeForm shift H| ≤ ∏ u, cubeNorm shift (H u))
    (htriangle : cubeNorm shift (fun x ↦ ν x + 1) ≤
      cubeNorm shift (fun x ↦ ν x - 1) + 2) :
    |cubeForm shift (doubledTuple v (fun x ↦ ν x - 1) F)| ≤
      B ^ (Fintype.card (V × V) - 1) * 3 ^ (Fintype.card (V × V) - 1) *
        (cubeNorm shift (fun x ↦ ν x - 1) +
          cubeNorm shift (fun x ↦ ν x - 1) ^ Fintype.card (V × V)) := by
  classical
  let : Nonempty V := ⟨v⟩
  let a := cubeNorm shift (fun x ↦ ν x - 1)
  have ha : 0 ≤ a := cubeNorm_nonneg _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hdom (u : V × V) (hu : u ≠ (v, v)) :
      cubeNorm shift (doubledTuple v (fun x ↦ ν x - 1) F u) ≤ B * (a + 2) := by
    apply (cubeNorm_domination shift _ ν B hB0 ?_).trans
      (mul_le_mul_of_nonneg_left htriangle hB0)
    intro x
    unfold doubledTuple
    split_ifs with hb ha'
    · exact False.elim (hu (Prod.ext ha' hb))
    · exact hF _ x
    · exact hF _ x
    · have hb' : 1 ≤ B * (ν x + 1) := by nlinarith [hν x]
      simpa using hb'
  have hc := hGCS (doubledTuple v (fun x ↦ ν x - 1) F)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (v, v)),
    doubledTuple_root] at hc
  have hp : (∏ u ∈ Finset.univ.erase (v, v),
      cubeNorm shift (doubledTuple v (fun x ↦ ν x - 1) F u)) ≤
      (B * (a + 2)) ^ (Fintype.card (V × V) - 1) := by
    calc
      _ ≤ ∏ _u ∈ Finset.univ.erase (v, v), B * (a + 2) :=
        Finset.prod_le_prod (fun _ _ ↦ cubeNorm_nonneg _ _)
          (fun u hu ↦ hdom u (Finset.mem_erase.mp hu).1)
      _ = _ := by simp
  have hcard : Fintype.card (V × V) - 1 + 1 = Fintype.card (V × V) := by
    have hpos := Fintype.card_pos (α := V × V)
    omega
  calc
    _ ≤ a * (B * (a + 2)) ^ (Fintype.card (V × V) - 1) :=
      hc.trans (mul_le_mul_of_nonneg_left hp ha)
    _ = B ^ (Fintype.card (V × V) - 1) *
        (a * (a + 2) ^ (Fintype.card (V × V) - 1)) := by rw [mul_pow]; ring
    _ ≤ B ^ (Fintype.card (V × V) - 1) *
        (3 ^ (Fintype.card (V × V) - 1) * (a + a ^ Fintype.card (V × V))) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB0 _)
      simpa only [hcard] using small_power_envelope a ha (Fintype.card (V × V) - 1)
    _ = _ := by ring

end GCSBound

section AveragedDoubledCube

variable {G V T H : Type*} [Fintype G] [AddCommGroup G] [Fintype V] [DecidableEq V]
  [Fintype T] [Fintype H]

def crossShift (left right : T → V → G) (t : T × T) (u : V × V) : G :=
  left t.1 u.1 + right t.2 u.2

omit [DecidableEq V] in
theorem doubled_cube_parameter_slices (shift : H → T → V → G)
    (F : (V × V) → G → ℝ) :
    cubeForm (doubledShift (fun t : H × T ↦ shift t.1 t.2)) F =
      average (fun h ↦ average (fun h' ↦ cubeForm (crossShift (shift h) (shift h')) F)) := by
  unfold cubeForm
  simp only [average_prod_type]
  congr 1
  funext h
  rw [average_comm]
  rfl

theorem average_le_power_moment_root {A : Type*} [Fintype A] [Nonempty A]
    (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (k : ℕ) (hk : 0 < k) (γ : ℝ)
    (hmoment : average (fun x ↦ f x ^ k) ≤ γ) :
    average f ≤ γ ^ ((k : ℝ)⁻¹) := by
  have hid (x : A) : (f x ^ k) ^ ((k : ℝ)⁻¹) = f x :=
    Real.pow_rpow_inv_natCast (hf x) hk.ne'
  have hmean := average_rpow_inv_le (fun x ↦ f x ^ k) (fun x ↦ pow_nonneg (hf x) k)
    (k : ℝ) (by exact_mod_cast hk)
  simp only [hid] at hmean
  apply hmean.trans
  exact Real.rpow_le_rpow (average_nonneg _ (fun x ↦ pow_nonneg (hf x) k)) hmoment (by positivity)

/-- Proposition 3.3 enters only through the displayed averaged doubled box
moment. The two h blocks remain independent throughout this estimate. -/
theorem averaged_weighted_square_bound [Nonempty H]
    (shift : H → T → V → G) (v : V) (ν : G → ℝ) (F : V → G → ℝ)
    (B γ : ℝ) (hB : 1 ≤ B) (hν : ∀ x, 0 ≤ ν x)
    (hF : ∀ u x, |F u x| ≤ B * (ν x + 1))
    (hGCS : ∀ h h' (A : (V × V) → G → ℝ),
      |cubeForm (crossShift (shift h) (shift h')) A| ≤
        ∏ u, cubeNorm (crossShift (shift h) (shift h')) (A u))
    (htriangle : ∀ h h', cubeNorm (crossShift (shift h) (shift h')) (fun x ↦ ν x + 1) ≤
      cubeNorm (crossShift (shift h) (shift h')) (fun x ↦ ν x - 1) + 2)
    (hTZ33 : average (fun h ↦ average (fun h' ↦
      cubeNorm (crossShift (shift h) (shift h')) (fun x ↦ ν x - 1) ^
        Fintype.card (V × V))) ≤ γ) :
    |average (fun x ↦ (ν x - 1) *
      rerootedDual (fun t : H × T ↦ shift t.1 t.2) v F x ^ 2)| ≤
      B ^ (Fintype.card (V × V) - 1) * 3 ^ (Fintype.card (V × V) - 1) *
        (γ ^ ((Fintype.card (V × V) : ℝ)⁻¹) + γ) := by
  classical
  let : Nonempty V := ⟨v⟩
  let a (h : H × H) := cubeNorm (crossShift (shift h.1) (shift h.2)) (fun x ↦ ν x - 1)
  let C := B ^ (Fintype.card (V × V) - 1) * 3 ^ (Fintype.card (V × V) - 1)
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (by positivity)
  have ha : ∀ h, 0 ≤ a h := fun _ ↦ cubeNorm_nonneg _ _
  have hmoment : average (fun h ↦ a h ^ Fintype.card (V × V)) ≤ γ := by
    simpa only [average_prod_type] using hTZ33
  have hfirst := average_le_power_moment_root a ha (Fintype.card (V × V))
    Fintype.card_pos γ hmoment
  rw [weighted_square_eq_doubled_cube, doubled_cube_parameter_slices,
    ← average_prod_type (fun hh : H × H ↦
      cubeForm (crossShift (shift hh.1) (shift hh.2)) (doubledTuple v (fun x ↦ ν x - 1) F))]
  calc
    _ ≤ average (fun h : H × H ↦
        |cubeForm (crossShift (shift h.1) (shift h.2)) (doubledTuple v (fun x ↦ ν x - 1) F)|) :=
      abs_average_le_average_abs _
    _ ≤ average (fun h ↦ C * (a h + a h ^ Fintype.card (V × V))) := by
      apply average_mono
      intro h
      exact doubled_cube_bound_of_gcs _ v ν F B hB hν hF (hGCS h.1 h.2) (htriangle h.1 h.2)
    _ = C * (average a + average (fun h ↦ a h ^ Fintype.card (V × V))) := by
      rw [average_const_mul]
      unfold average
      rw [Finset.sum_add_distrib, add_div]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hfirst hmoment) hC

end AveragedDoubledCube

/-- Positive finite error budgets are chosen backwards from the requested
final error. The same cancellation tolerance serves every induction level. -/
theorem exists_densification_budget (mass fourth ε : ℝ)
    (hmass : 0 ≤ mass) (_hfourth : 0 ≤ fourth) (hε : 0 < ε) (k : ℕ) :
    ∃ cancellation : ℝ, 0 < cancellation ∧
      ∃ error cutoff : ℕ → ℝ,
        (∀ n, 0 < error n) ∧ (∀ n, 0 < cutoff n) ∧
        (∀ n ≤ k, error n ≤ ε) ∧
        (∀ n < k, mass * (cancellation + cutoff n * error n + fourth / cutoff n ^ 2) ≤
          error (n + 1) ^ 2) := by
  induction k generalizing ε with
  | zero =>
    refine ⟨1, by norm_num, (fun _ ↦ ε), (fun _ ↦ 1), (fun _ ↦ hε),
      (fun _ ↦ by norm_num), (fun _ _ ↦ le_rfl), ?_⟩
    intro n hn
    omega
  | succ k ih =>
    let m := mass + 1
    have hm : 0 < m := by dsimp [m]; linarith
    let c := ε ^ 2 / (4 * m)
    have hc : 0 < c := div_pos (sq_pos_of_pos hε) (mul_pos (by norm_num) hm)
    let M := max 1 (fourth / c + 1)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM : 0 < M := zero_lt_one.trans_le hM1
    have hMc : fourth / c ≤ M := (le_add_of_nonneg_right (by norm_num)).trans (le_max_right _ _)
    have hM2 : fourth ≤ c * M ^ 2 := by
      have h1 : fourth ≤ M * c := (div_le_iff₀ hc).mp hMc
      have h2 : M ≤ M ^ 2 := by nlinarith
      nlinarith only [h1, mul_le_mul_of_nonneg_left h2 hc.le]
    have htail : fourth / M ^ 2 ≤ c := (div_le_iff₀ (sq_pos_of_pos hM)).mpr (by nlinarith)
    let previous := min ε (c / M)
    have hp : 0 < previous := lt_min hε (div_pos hc hM)
    have hpε : previous ≤ ε := min_le_left _ _
    have hpM : M * previous ≤ c := by
      have h := (le_div_iff₀ hM).mp (min_le_right ε (c / M))
      simpa only [mul_comm] using h
    obtain ⟨δ, hδ, oldError, oldCutoff, he, hcut, hebound, hbudget⟩ := ih previous hp
    let error (n : ℕ) := if n = k + 1 then ε else oldError n
    let cutoff (n : ℕ) := if n = k then M else oldCutoff n
    refine ⟨min δ c, lt_min hδ hc, error, cutoff, ?_, ?_, ?_, ?_⟩
    · intro n
      dsimp [error]
      split_ifs <;> first | exact hε | exact he n
    · intro n
      dsimp [cutoff]
      split_ifs <;> first | exact hM | exact hcut n
    · intro n hn
      dsimp [error]
      split_ifs with h
      · exact le_rfl
      · exact (hebound n (by omega)).trans hpε
    · intro n hn
      by_cases hnk : n = k
      · subst n
        have hprev := hebound k le_rfl
        have hscale : (4 * m) * c = ε ^ 2 := by
          dsimp [c]
          field_simp
        have hkk : k ≠ k + 1 := by omega
        simp only [cutoff, error, hkk, ↓reduceIte]
        have hb : min δ c + M * oldError k + fourth / M ^ 2 ≤ 3 * c := by
          have hδc := min_le_right δ c
          have hmul := mul_le_mul_of_nonneg_left hprev hM.le
          linarith
        have hmcomp : mass * (3 * c) ≤ ε ^ 2 := by
          dsimp [m] at hscale
          nlinarith [mul_nonneg hmass hc.le]
        exact (mul_le_mul_of_nonneg_left hb hmass).trans hmcomp
      · have hnk' : n < k := by omega
        have h₁ : n ≠ k + 1 := by omega
        have h₂ : n + 1 ≠ k + 1 := by omega
        simp only [cutoff, error, hnk, h₁, h₂, ↓reduceIte]
        apply le_trans _ (hbudget n hnk')
        apply mul_le_mul_of_nonneg_left _ hmass
        linarith [min_le_left δ c]

theorem exists_positive_moment_tolerance (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (k : ℕ) (hk : 0 < k) :
    ∃ γ : ℝ, 0 < γ ∧ C * (γ ^ ((k : ℝ)⁻¹) + γ) ≤ δ := by
  let b := min 1 (δ / (2 * C + 1))
  have hden : 0 < 2 * C + 1 := by linarith
  have hb : 0 < b := lt_min (by norm_num) (div_pos hδ hden)
  have hb1 : b ≤ 1 := min_le_left _ _
  have hbc : b * (2 * C + 1) ≤ δ :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hpow : b ^ k ≤ b := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hb.le hb1) hb.le).trans_eq (one_mul b)
  refine ⟨b ^ k, pow_pos hb k, ?_⟩
  rw [Real.pow_rpow_inv_natCast hb.le hk.ne']
  nlinarith [mul_le_mul_of_nonneg_left hpow hC]

set_option maxHeartbeats 800000 in
/-- The complete finite densification implication with uniform positive
tolerances. No coherent model is chosen or modified here: any specified
residual with the concrete bounded-test correlations is upgraded. The
displayed GCS, triangle, Prop 3.3 and Lemma 3.8 inputs still refer to the
actual finite cubes, and the concrete direction wrapper fixes their scope. -/
theorem exists_finite_densification_accuracy
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (B mass C ε : ℝ) (hB : 1 ≤ B) (hmass0 : 0 ≤ mass) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ β γ : ℝ, 0 < β ∧ 0 < γ ∧
      ∀ {G H T : Type*} [Fintype G] [AddCommGroup G] [Fintype H] [Nonempty H] [Fintype T]
        (shift : H → T → V → G) (root : V) (ν h : G → ℝ),
        (∀ x, 0 ≤ ν x) → (∀ x, |h x| ≤ B * (ν x + 1)) → average ν ≤ mass →
        (∀ a a' (F : (V × V) → G → ℝ),
          |cubeForm (crossShift (shift a) (shift a')) F| ≤
            ∏ u, cubeNorm (crossShift (shift a) (shift a')) (F u)) →
        (∀ a a', cubeNorm (crossShift (shift a) (shift a')) (fun x ↦ ν x + 1) ≤
          cubeNorm (crossShift (shift a) (shift a')) (fun x ↦ ν x - 1) + 2) →
        (average (fun a ↦ average (fun a' ↦
          cubeNorm (crossShift (shift a) (shift a')) (fun x ↦ ν x - 1) ^
            Fintype.card (V × V))) ≤ γ) →
        (∀ v, v ≠ root → average (fun x ↦
          rerootedDual (fun t : H × T ↦ shift t.1 t.2) v (fun _ y ↦ ν y + 1) x ^ 4) ≤ C) →
        (∀ F : V → G → ℝ, MaskedTuple root ν h ∅ F →
          |cubeForm (fun t : H × T ↦ shift t.1 t.2) F| ≤ β) →
        ∀ (S : Finset V), root ∉ S → ∀ F : V → G → ℝ,
          MaskedTuple root ν h S F →
          |cubeForm (fun t : H × T ↦ shift t.1 t.2) F| ≤ ε := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let fourth := (B ^ (Fintype.card V - 1)) ^ 4 * C
  have hfourth0 : 0 ≤ fourth := mul_nonneg (by positivity) hC
  obtain ⟨δ, hδ, error, cutoff, he, hcut, hebound, hbudget⟩ :=
    exists_densification_budget mass fourth ε hmass0 hfourth0 hε (Fintype.card V)
  let factor := B ^ (Fintype.card (V × V) - 1) * 3 ^ (Fintype.card (V × V) - 1)
  have hfactor : 0 ≤ factor := mul_nonneg (pow_nonneg hB0 _) (by positivity)
  obtain ⟨γ, hγ, hγbound⟩ := exists_positive_moment_tolerance factor δ hfactor hδ
    (Fintype.card (V × V)) Fintype.card_pos
  refine ⟨error 0, γ, he 0, hγ, ?_⟩
  intro G H T _ _ _ _ _ shift root ν h hν hh hmass hGCS htriangle hTZ33 hTZ38 hbase S hS F hF
  have hcancel (v : V) (hv : v ≠ root) (F : V → G → ℝ)
      (hdom : ∀ u x, |F u x| ≤ B * (ν x + 1)) :
      |average (fun x ↦ (ν x - 1) *
        rerootedDual (fun t : H × T ↦ shift t.1 t.2) v F x ^ 2)| ≤ δ :=
    (averaged_weighted_square_bound shift v ν F B γ hB hν hdom hGCS htriangle hTZ33).trans hγbound
  have hfourth (v : V) (hv : v ≠ root) (F : V → G → ℝ)
      (hdom : ∀ u x, |F u x| ≤ B * (ν x + 1)) :
      average (fun x ↦ rerootedDual (fun t : H × T ↦ shift t.1 t.2) v F x ^ 4) ≤ fourth :=
    fourth_moment_from_product_majorant _ v ν F B C hB0 hdom (hTZ38 v hv)
  exact (finite_rerooted_induction _ root ν h B mass δ fourth error cutoff
    hν hB hh hmass (fun n ↦ (he n).le) hcut hbudget hbase hcancel hfourth S hS F hF).trans
      (hebound S.card (Finset.card_le_univ S))

section ResidualExpansion

variable {G V T : Type*} [Fintype G] [AddCommGroup G] [Fintype V] [DecidableEq V]
  [Fintype T]

def residualMask (root : V) (h a b : G → ℝ) (S : Finset V) (u : V) (x : G) : ℝ :=
  if u = root then h x else if u ∈ S then a x else b x

omit [Fintype V] in
theorem prod_add_eq_sum_masks (U : Finset V) (a b : V → ℝ) :
    (∏ u ∈ U, (a u + b u)) =
      ∑ S ∈ U.powerset, ∏ u ∈ U, if u ∈ S then a u else b u := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_ite]
  have hsubset := Finset.mem_powerset.mp hS
  have h₁ : U.filter (fun u ↦ u ∈ S) = S := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h ↦ ⟨hsubset h, h⟩⟩
  have h₂ : U.filter (fun u ↦ u ∉ S) = U \ S := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff]
  rw [h₁, h₂]

theorem average_finset_sum {A J : Type*} [Fintype A] (S : Finset J) (F : J → A → ℝ) :
    average (fun x ↦ ∑ j ∈ S, F j x) = ∑ j ∈ S, average (F j) := by
  unfold average
  rw [Finset.sum_comm, Finset.sum_div]

omit [Fintype G] in
theorem residualMask_product (root : V) (h a b : G → ℝ) (S : Finset V)
    (shift : V → G) (x : G) :
    (∏ u, residualMask root h a b S u (x + shift u)) =
      h (x + shift root) * ∏ u ∈ Finset.univ.erase root,
        if u ∈ S then a (x + shift u) else b (x + shift u) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ root)]
  simp only [residualMask, ↓reduceIte]
  congr 1
  apply Finset.prod_congr rfl
  intro u hu
  simp only [(Finset.mem_erase.mp hu).1, ↓reduceIte]

/-- Multilinearity at every nonroot vertex is an exact finite powerset sum. -/
theorem cubeForm_nonroot_expansion (shift : T → V → G) (root : V)
    (h a b : G → ℝ) (B : ℝ) :
    cubeForm shift (fun u x ↦ if u = root then h x else B * (a x + b x)) =
      B ^ (Fintype.card V - 1) *
        ∑ S ∈ (Finset.univ.erase root).powerset, cubeForm shift (residualMask root h a b S) := by
  have hpoint (t : T) (x : G) :
      (∏ u, (if u = root then h (x + shift t u) else B * (a (x + shift t u) + b (x + shift t u)))) =
        B ^ (Fintype.card V - 1) * ∑ S ∈ (Finset.univ.erase root).powerset,
          ∏ u, residualMask root h a b S u (x + shift t u) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ root)]
    simp only [↓reduceIte]
    have ho : (∏ u ∈ Finset.univ.erase root,
        if u = root then h (x + shift t u) else B * (a (x + shift t u) + b (x + shift t u))) =
        ∏ u ∈ Finset.univ.erase root, B * (a (x + shift t u) + b (x + shift t u)) := by
      apply Finset.prod_congr rfl
      intro u hu
      simp only [(Finset.mem_erase.mp hu).1, ↓reduceIte]
    rw [ho, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ,
      prod_add_eq_sum_masks]
    simp_rw [residualMask_product]
    rw [← Finset.mul_sum]
    ring
  unfold cubeForm
  simp_rw [hpoint, average_const_mul, average_finset_sum]

omit [Fintype G] [AddCommGroup G] [Fintype V] in
theorem residualMask_admissible (root : V) (ν p g : G → ℝ) (B : ℝ) (hB : 0 < B)
    (hp : ∀ x, 0 ≤ p x) (hg : ∀ x, 0 ≤ g x)
    (hpcap : ∀ x, p x ≤ B * ν x) (hgcap : ∀ x, g x ≤ B)
    (S : Finset V) :
    MaskedTuple root ν (fun x ↦ p x - g x) S
      (residualMask root (fun x ↦ p x - g x) (fun x ↦ p x / B) (fun x ↦ -(g x / B)) S) := by
  constructor
  · funext x
    simp [residualMask]
  · intro u hu x
    simp only [residualMask, hu, ↓reduceIte]
    split_ifs
    · rw [abs_of_nonneg (div_nonneg (hp x) hB.le)]
      exact (div_le_iff₀ hB).mpr (by simpa only [mul_comm] using hpcap x)
    · rw [abs_neg, abs_of_nonneg (div_nonneg (hg x) hB.le)]
      exact (div_le_one hB).mpr (hgcap x)

/-- The admissible tuple bounds give the self-dual correlation of the
unchanged coherent residual. The loss is explicit and depends only on B
and the fixed number of cube vertices. -/
theorem self_cube_bound_from_admissible (shift : T → V → G) (root : V)
    (ν p g : G → ℝ) (B ε : ℝ) (hB : 0 < B)
    (hp : ∀ x, 0 ≤ p x) (hg : ∀ x, 0 ≤ g x)
    (hpcap : ∀ x, p x ≤ B * ν x) (hgcap : ∀ x, g x ≤ B)
    (hadmissible : ∀ S : Finset V, root ∉ S → ∀ F : V → G → ℝ,
      MaskedTuple root ν (fun x ↦ p x - g x) S F → |cubeForm shift F| ≤ ε) :
    |cubeForm shift (fun _ x ↦ p x - g x)| ≤ (2 * B) ^ (Fintype.card V - 1) * ε := by
  let h := fun x ↦ p x - g x
  let a := fun x ↦ p x / B
  let b := fun x ↦ -(g x / B)
  have heq : (fun _ x ↦ p x - g x) =
      (fun u x ↦ if u = root then h x else B * (a x + b x)) := by
    funext u x
    dsimp [h, a, b]
    split_ifs
    · rfl
    · field_simp
      ring
  rw [heq, cubeForm_nonroot_expansion, abs_mul, abs_of_nonneg (pow_nonneg hB.le _)]
  calc
    _ ≤ B ^ (Fintype.card V - 1) *
        ∑ S ∈ (Finset.univ.erase root).powerset, |cubeForm shift (residualMask root h a b S)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hB.le _)
    _ ≤ B ^ (Fintype.card V - 1) * ∑ _S ∈ (Finset.univ.erase root).powerset, ε := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB.le _)
      apply Finset.sum_le_sum
      intro S hS
      apply hadmissible S ?_ _ (residualMask_admissible root ν p g B hB hp hg hpcap hgcap S)
      intro hr
      exact (Finset.mem_erase.mp ((Finset.mem_powerset.mp hS) hr)).1 rfl
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_powerset,
        Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, mul_pow]
      ring

end ResidualExpansion

section TriangleFromGCS

variable {G V T : Type*} [Fintype G] [AddCommGroup G] [Fintype V] [DecidableEq V]
  [Nonempty V] [Fintype T]

omit [DecidableEq V] in
theorem cubeNorm_pow_card (shift : T → V → G) (f : G → ℝ) :
    cubeNorm shift f ^ Fintype.card V = |cubeForm shift (fun _ ↦ f)| :=
  Real.rpow_inv_natCast_pow (abs_nonneg _) Fintype.card_ne_zero

/-- The ordinary norm triangle inequality is derived from the literal
mixed GCS input by a finite product expansion; it is not an extra assumption. -/
theorem cubeNorm_triangle_of_gcs (shift : T → V → G)
    (hGCS : ∀ F : V → G → ℝ, |cubeForm shift F| ≤ ∏ u, cubeNorm shift (F u))
    (f g : G → ℝ) : cubeNorm shift (fun x ↦ f x + g x) ≤ cubeNorm shift f + cubeNorm shift g := by
  let family (S : Finset V) (u : V) := if u ∈ S then f else g
  have heq : cubeForm shift (fun _ x ↦ f x + g x) =
      ∑ S ∈ Finset.univ.powerset, cubeForm shift (family S) := by
    unfold cubeForm
    simp_rw [prod_add_eq_sum_masks, average_finset_sum]
    simp only [family, ite_apply]
  have hpow : cubeNorm shift (fun x ↦ f x + g x) ^ Fintype.card V ≤
      (cubeNorm shift f + cubeNorm shift g) ^ Fintype.card V := by
    rw [cubeNorm_pow_card, heq]
    calc
      _ ≤ ∑ S ∈ Finset.univ.powerset, |cubeForm shift (family S)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ Finset.univ.powerset, ∏ u, cubeNorm shift (family S u) :=
        Finset.sum_le_sum (fun S _ ↦ hGCS (family S))
      _ = _ := by
        have hid (S : Finset V) (u : V) : cubeNorm shift (family S u) =
            if u ∈ S then cubeNorm shift f else cubeNorm shift g := by
          dsimp [family]
          split_ifs <;> rfl
        simp only [hid]
        rw [← prod_add_eq_sum_masks]
        simp
  exact (pow_le_pow_iff_left₀ (cubeNorm_nonneg _ _)
    (add_nonneg (cubeNorm_nonneg _ _) (cubeNorm_nonneg _ _)) Fintype.card_ne_zero).mp hpow

theorem cubeNorm_majorant_le_of_gcs [Nonempty T] (shift : T → V → G) (ν : G → ℝ)
    (hGCS : ∀ F : V → G → ℝ, |cubeForm shift F| ≤ ∏ u, cubeNorm shift (F u)) :
    cubeNorm shift (fun x ↦ ν x + 1) ≤ cubeNorm shift (fun x ↦ ν x - 1) + 2 := by
  have h := cubeNorm_triangle_of_gcs shift hGCS (fun x ↦ ν x - 1) (fun _ ↦ 2)
  have hone : cubeNorm shift (fun _ ↦ 2) = 2 := by
    simpa only [mul_one, cubeNorm_one, mul_one] using
      cubeNorm_mul_constant shift (fun _ ↦ 1) 2 (by norm_num)
  have heq : (fun x ↦ (ν x - 1) + 2) = fun x ↦ ν x + 1 := by funext x; ring
  simpa only [heq, hone] using h

end TriangleFromGCS

set_option maxHeartbeats 800000 in
/-- Uniform self-dual densification of a specified coherent residual. The
entire new implication is proved from bounded correlations and the concrete
published cube/moment inputs; it does not alter the model g. -/
theorem exists_coherent_self_cube_accuracy
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (B mass C ε : ℝ) (hB : 1 ≤ B) (hmass0 : 0 ≤ mass) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ β γ : ℝ, 0 < β ∧ 0 < γ ∧
      ∀ {G H T : Type*} [Fintype G] [AddCommGroup G] [Fintype H] [Nonempty H]
        [Fintype T] [Nonempty T] (shift : H → T → V → G) (root : V) (ν p g : G → ℝ),
        (∀ x, 0 ≤ ν x) → (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ g x) →
        (∀ x, p x ≤ B * ν x) → (∀ x, g x ≤ B) → average ν ≤ mass →
        (∀ a a' (F : (V × V) → G → ℝ),
          |cubeForm (crossShift (shift a) (shift a')) F| ≤
            ∏ u, cubeNorm (crossShift (shift a) (shift a')) (F u)) →
        (average (fun a ↦ average (fun a' ↦
          cubeNorm (crossShift (shift a) (shift a')) (fun x ↦ ν x - 1) ^
            Fintype.card (V × V))) ≤ γ) →
        (∀ v, v ≠ root → average (fun x ↦
          rerootedDual (fun t : H × T ↦ shift t.1 t.2) v (fun _ y ↦ ν y + 1) x ^ 4) ≤ C) →
        (∀ F : V → G → ℝ, MaskedTuple root ν (fun x ↦ p x - g x) ∅ F →
          |cubeForm (fun t : H × T ↦ shift t.1 t.2) F| ≤ β) →
        |cubeForm (fun t : H × T ↦ shift t.1 t.2) (fun _ x ↦ p x - g x)| ≤ ε := by
  let factor := (2 * B) ^ (Fintype.card V - 1)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hfactor : 0 ≤ factor := pow_nonneg (by positivity) _
  let δ := ε / (factor + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨β, γ, hβ, hγ, hresult⟩ := exists_finite_densification_accuracy
    (V := V) B mass C δ hB hmass0 hC hδ
  refine ⟨β, γ, hβ, hγ, ?_⟩
  intro G H T _ _ _ _ _ _ shift root ν p g hν hp hg hpcap hgcap hmass hGCS hTZ33 hTZ38 hbase
  have hres : ∀ x, |p x - g x| ≤ B * (ν x + 1) := by
    intro x
    rw [abs_le]
    constructor <;> nlinarith [hp x, hg x, hpcap x, hgcap x]
  have htriangle (a a' : H) := cubeNorm_majorant_le_of_gcs
    (crossShift (shift a) (shift a')) ν (hGCS a a')
  have hadmissible := hresult shift root ν (fun x ↦ p x - g x) hν hres hmass
    hGCS htriangle hTZ33 hTZ38 hbase
  apply (self_cube_bound_from_admissible _ root ν p g B δ hB0 hp hg hpcap hgcap hadmissible).trans
  have hbound : factor * δ ≤ ε := by
    have heq : (factor + 1) * δ = ε := by dsimp [δ]; field_simp
    nlinarith only [heq, hδ.le]
  exact hbound

end

end PrimeLattice.CoherentDensification
