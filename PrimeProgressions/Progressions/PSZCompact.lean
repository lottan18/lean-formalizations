import Progressions.Grid
import Progressions.Lift
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Abel

/-!
# Compact polynomial recurrence

This is the compact-orbit part of polynomial recurrence. The recurrence
bound is uniform over polynomial coefficients. In particular, it applies
after arbitrary integral dilations, which gives positive lower density.

The induction on degree uses approximate additivity on a finite list of
times. An extra time is produced by simultaneous lower-degree recurrence
for the increments at the preceding differences. The length of the list
depends on a finite cover of the orbit, not on the coefficients.
-/

noncomputable section
open Finset PrimeLattice Polynomial
namespace Progressions.PSZ

variable {G : Type*} [AddCommGroup G]

/-- A displacement seminorm whose balls give a totally bounded uniformity.
The colouring formulation only uses one finite cover at a time. -/
structure CompactDisplacement (δ : G → ℝ) : Prop where
  zero : δ 0 = 0
  sub : ∀ x y, δ (x - y) ≤ δ x + δ y
  cover : ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, ∃ χ : G → Fin r,
    ∀ x y, χ x = χ y → δ (x - y) < ε

/-- A polynomial sequence with value zero at the origin, expressed through
successive normalised differences. -/
def BasedPoly : ℕ → (ℕ → G) → Prop
  | 0, P => ∀ n, P n = 0
  | D+1, P => P 0 = 0 ∧
    ∀ a : ℕ, BasedPoly D (fun n => P (a+n) - P a - P n)

namespace BasedPoly

lemma zero {D : ℕ} {P : ℕ → G} (h : BasedPoly D P) : P 0 = 0 := by
  cases D with
  | zero => exact (show ∀ n, P n = 0 from h) 0
  | succ D => rw [BasedPoly] at h; exact h.1

lemma shift {D : ℕ} {P : ℕ → G} (h : BasedPoly (D+1) P) (a : ℕ) :
    BasedPoly D (fun n => P (a+n) - P a - P n) := by
  rw [BasedPoly] at h
  exact h.2 a

lemma dilate {D : ℕ} {P : ℕ → G} (h : BasedPoly D P) (b : ℕ) :
    BasedPoly D (fun n => P (b*n)) := by
  induction D generalizing P with
  | zero =>
    rw [BasedPoly] at h ⊢
    exact fun n => h _
  | succ D ih =>
    rw [BasedPoly]
    refine ⟨by simpa using h.zero,fun a => ?_⟩
    simp_rw [Nat.mul_add]
    exact ih (h.shift (b*a))

end BasedPoly

namespace CompactDisplacement

variable {δ : G → ℝ} (hδ : CompactDisplacement δ)

include hδ

private lemma combine (x y z : G) :
    δ (x + y - z) ≤ δ x + δ y + δ z := by
  have hn := hδ.sub 0 y
  rw [zero_sub,hδ.zero,zero_add] at hn
  have hp := hδ.sub x (-y)
  rw [sub_neg_eq_add] at hp
  exact (hδ.sub _ _).trans <| add_le_add_left (hp.trans (add_le_add_right hn _)) _

private lemma extend {ι : Type} {P : ι → ℕ → G} {a : ℕ → ℕ}
    {ε : ℝ} {L k n : ℕ} (he : 0 < ε) (hn : 0 < n)
    (ha : ∀ i ≤ k, a i ≤ L ∧ ∀ j ≤ i, a j ≤ a i ∧
        (j < i → a j < a i) ∧
        ∀ u, δ (P u (a i) - P u (a j) - P u (a i - a j)) ≤ (i:ℝ)*2*ε)
    (hz : ∀ u, P u 0 = 0)
    (hs : ∀ u, ∀ j ≤ k, δ (P u (a k - a j + n) - P u (a k - a j) - P u n) < ε)
    (ht : ∀ u, δ (P u (a k + n) - P u (a k) - P u n) < ε) :
    ∃ b : ℕ → ℕ, ∀ i ≤ k+1, b i ≤ L+n ∧ ∀ j ≤ i, b j ≤ b i ∧
        (j < i → b j < b i) ∧
        ∀ u, δ (P u (b i) - P u (b j) - P u (b i - b j)) ≤ (i:ℝ)*2*ε := by
  let b := Function.update a (k+1) (a k+n)
  have eq (i : ℕ) (hi : i ≤ k) : b i = a i :=
    Function.update_of_ne (by omega) _ _
  have endpt : b (k+1) = a k+n := Function.update_self _ _ _
  refine ⟨b,fun i hi => ?_⟩
  by_cases heq : i = k+1
  · subst i
    rw [endpt]
    refine ⟨Nat.add_le_add_right (ha k le_rfl).1 n,fun j hj => ?_⟩
    by_cases hje : j = k+1
    · subst j
      rw [endpt]
      refine ⟨le_rfl,by omega,fun u => ?_⟩
      rw [sub_self, Nat.sub_self,hz,sub_self,hδ.zero]
      positivity
    have hjk : j ≤ k := by omega
    rw [eq j hjk]
    obtain ⟨hjk',_,hbound⟩ := (ha k le_rfl).2 j hjk
    refine ⟨by omega,by omega,fun u => ?_⟩
    rw [Nat.sub_add_comm hjk']
    let A := P u (a k) - P u (a j) - P u (a k - a j)
    let B := P u (a k+n) - P u (a k) - P u n
    let C := P u (a k-a j+n) - P u (a k-a j) - P u n
    have heq : P u (a k+n) - P u (a j) - P u (a k-a j+n) = A+B-C := by
      unfold A B C
      abel
    rw [heq,Nat.cast_succ]
    apply (hδ.combine _ _ _).trans
    have hA : δ A ≤ (k:ℝ)*2*ε := hbound u
    have hB : δ B < ε := ht u
    have hC : δ C < ε := hs u j hjk
    linarith
  · have hik : i ≤ k := by omega
    rw [eq i hik]
    refine ⟨(ha i hik).1.trans (Nat.le_add_right _ _),fun j hj => ?_⟩
    rw [eq j (hj.trans hik)]
    exact (ha i hik).2 j hj

private lemma list {ι : Type} [Fintype ι] {D : ℕ} {ε : ℝ} (he : 0 < ε)
    (lower : ∀ (κ : Type) [Fintype κ], ∃ T : ℕ, ∀ Q : κ → ℕ → G,
      (∀ u, BasedPoly D (Q u)) → ∃ n : ℕ, 0 < n ∧ n ≤ T ∧ ∀ u, δ (Q u n) < ε)
    (k : ℕ) :
    ∃ L : ℕ, ∀ P : ι → ℕ → G, (∀ u, BasedPoly (D+1) (P u)) →
    ∃ a : ℕ → ℕ, ∀ i ≤ k, a i ≤ L ∧ ∀ j ≤ i, a j ≤ a i ∧
        (j < i → a j < a i) ∧
        ∀ u, δ (P u (a i) - P u (a j) - P u (a i - a j)) ≤ (i:ℝ)*2*ε := by
  induction k with
  | zero =>
    refine ⟨0,fun P hP => ⟨fun _ => 0,fun i hi => ⟨le_rfl,fun j hj =>
        ⟨le_rfl,by omega,fun u => ?_⟩⟩⟩⟩
    simp only [Nat.sub_self, (hP u).zero,sub_self,hδ.zero]
    positivity
  | succ k ih =>
    obtain ⟨L,hl⟩ := ih
    obtain ⟨T,ht⟩ := lower (ι × Option (Fin (k+1)))
    refine ⟨L+T,fun P hP => ?_⟩
    obtain ⟨a,ha⟩ := hl P hP
    let offset : Option (Fin (k+1)) → ℕ
      | none => a k
      | some j => a k - a j.val
    let Q : ι × Option (Fin (k+1)) → ℕ → G :=
      fun ⟨u,j⟩ n => P u (offset j+n) - P u (offset j) - P u n
    obtain ⟨n,hn,hnt,hQ⟩ := ht Q (fun ⟨u,j⟩ => (hP u).shift (offset j))
    obtain ⟨b,hb⟩ := hδ.extend he hn ha (fun u => (hP u).zero)
      (fun u j hj => hQ (u,some ⟨j,Nat.lt_succ_of_le hj⟩))
      (fun u => hQ (u,none))
    exact ⟨b,fun i hi => ⟨(hb i hi).1.trans (Nat.add_le_add_left hnt _),(hb i hi).2⟩⟩

/-- The witness bound depends on the displacement, degree, number of targets and
tolerance, but the polynomial coefficients are quantified afterwards. -/
theorem uniform (D : ℕ) (ι : Type) [Fintype ι] {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℕ, ∀ P : ι → ℕ → G, (∀ u, BasedPoly D (P u)) →
      ∃ t : ℕ, 0 < t ∧ t ≤ T ∧ ∀ u, δ (P u t) < ε := by
  classical
  induction D generalizing ι ε with
  | zero =>
    refine ⟨1, fun P hP => ⟨1,by decide,le_rfl,fun u => ?_⟩⟩
    rw [(show ∀ n, P u n = 0 from hP u) 1,hδ.zero]
    exact he
  | succ D ih =>
    obtain ⟨r,χ,hχ⟩ := hδ.cover (ε/2) (by positivity)
    let K := Fintype.card (ι → Fin r)
    let η := ε / (4*((K:ℝ)+1))
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨L,hl⟩ := hδ.list (ι:=ι) (D:=D) hη (fun κ _ => ih κ hη) K
    refine ⟨L,fun P hP => ?_⟩
    obtain ⟨a,ha⟩ := hl P hP
    let C : Fin (K+1) → ι → Fin r := fun i u => χ (P u (a i.val))
    have pair : ∃ i j : Fin (K+1), i < j ∧ C i = C j := by
      obtain ⟨i,j,hij,hc⟩ := Fintype.exists_ne_map_eq_of_card_lt C
        (by rw [Fintype.card_fin]; exact Nat.lt_succ_self K)
      rcases lt_or_gt_of_ne hij with h|h
      · exact ⟨i,j,h,hc⟩
      · exact ⟨j,i,h,hc.symm⟩
    obtain ⟨i,j,hij,hc⟩ := pair
    have hij' : i.val < j.val := hij
    have hj : j.val ≤ K := Nat.le_of_lt_succ j.isLt
    obtain ⟨hmax,hlen⟩ := ha j.val hj
    obtain ⟨_,hla,herr⟩ := hlen i.val hij'.le
    refine ⟨a j.val-a i.val,Nat.sub_pos_of_lt (hla hij'),
      (Nat.sub_le _ _).trans hmax,fun u => ?_⟩
    have hsmall := hχ _ _ (congrFun hc.symm u :
      χ (P u (a j.val)) = χ (P u (a i.val)))
    have h₁ := hδ.sub (P u (a j.val) - P u (a i.val))
      (P u (a j.val) - P u (a i.val) - P u (a j.val-a i.val))
    rw [sub_sub_cancel] at h₁
    have h₂ : (j.val:ℝ)*2*η ≤ ε/2 := by
      have h₃ : (j.val:ℝ) ≤ K := by exact_mod_cast hj
      have h₄ : η * (4*((K:ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right h₃ hη.le]
    linarith [herr u]

end CompactDisplacement
end Progressions.PSZ

