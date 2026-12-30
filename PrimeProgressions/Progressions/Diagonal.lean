import Progressions.Orthogonality
import Progressions.WTrick

/-! A check on the order of quantifiers in the last estimate after (4.10).
The diagonal lower bound uses nonnegative values of the uncentered weight.
Gowers–Cauchy–Schwarz transfers the obstruction to the centered norm. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes
open PrimeLattice.CoherentDensification
noncomputable section
namespace Progressions.Diagnostic
open Progressions.Dual

variable {G U Z Y : Type*} [Fintype G] [AddCommGroup G] [Fintype U]
  [Fintype Z] [Fintype Y] [Nonempty Y]

theorem diagonal (S : Z → U → G) (e : Y → Z) (hi : Function.Injective e)
    (hc : Fintype.card Z = Fintype.card Y * Fintype.card Y)
    (hd : ∀ y, ∃ t, ∀ u, S (e y) u = t)
    (nu : G → ℝ) (hn : ∀ x, 0 ≤ nu x) :
    average (fun x => nu x ^ Fintype.card U) ≤
      Fintype.card Y * cubeForm S (fun _ => nu) := by
  classical
  let f (z : Z) := average (fun x => ∏ u, nu (x + S z u))
  have hf (z) : 0 ≤ f z := average_nonneg _ fun _ => prod_nonneg (fun _ _ => hn _)
  have he (y) : f (e y) = average (fun x => nu x ^ Fintype.card U) := by
    obtain ⟨t,ht⟩ := hd y
    unfold f
    simp only [ht,prod_const,card_univ]
    exact average_equiv (Equiv.addRight t) (fun x => nu x ^ Fintype.card U)
  have hsum : (∑ y, f (e y)) ≤ ∑ z, f z := by
    rw [← sum_image hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hf z)
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hsum
  have hy : (0:ℝ)<Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  change _ ≤ (Fintype.card Y:ℝ) * ((∑ z, f z) / Fintype.card Z)
  rw [hc,Nat.cast_mul,← mul_div_assoc,mul_div_mul_left _ _ hy.ne',le_div_iff₀ hy,mul_comm]
  exact hsum

variable {s k M d N : ℕ} [NeZero M] [NeZero N] {A : Type}
abbrev trials (k s M : ℕ) := Fin k → Fin s → Fin M
def repeatDraw (u : trials k s M) : Fin k → T s M :=
  fun i j _ => u i j

theorem diagonal_box (q : A → Fin s → Box d N) (a : Fin k → A)
    {nu : Box d N → ℝ} (hn : ∀ x, 0 ≤ nu x) :
    average (fun x => nu x ^ Fintype.card (Fin k → V s)) ≤
      (M:ℝ)^(s*k) * cubeForm (joint M q a) (fun _ => nu) := by
  have hc : Fintype.card (trials k s M) = M^(s*k) := by
    simp [trials,pow_mul]
  rw [← Nat.cast_pow,← hc]
  apply diagonal _ repeatDraw _ _ _ nu hn
  · intro u v h
    exact funext (fun i => funext (fun j => congrFun (congrFun (congrFun h i) j) false))
  · simp only [T,GCS.Samples,trials,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    rw [← sq,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
    congr 1
    ring
  · intro y
    exact ⟨∑ i, offset (q (a i)) (y i),fun _ => rfl⟩

theorem high_moment {S : Finset (Box d N)} {c ρ : ℝ} {nu : Box d N → ℝ}
    (hc : 0 < c) (hn : ∀ x, 0 ≤ nu x) (h : ∀ x ∈ S, c ≤ nu x)
    (hf : ρ ≤ mass (fun x => if x ∈ S then c else 0)) {n : ℕ} (hpos : 0 < n) :
    ρ * c^(n-1) ≤ average (fun x => nu x ^ n) := by
  rw [mul_comm,← mass_eq_average]
  apply le_trans (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [← mass_smul]
  apply mass_mono
  intro x
  split
  · next hx =>
    rw [← pow_succ,Nat.sub_add_cancel hpos]
    exact pow_le_pow_left₀ hc.le (h x hx) n
  · rw [mul_zero]
    exact pow_nonneg (hn x) _

end Progressions.Diagnostic
