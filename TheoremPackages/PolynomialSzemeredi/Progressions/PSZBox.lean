import Progressions.BergelsonLeibman

/-! Polynomial Szemerédi for subsets of all sufficiently large integer
boxes. The bound on the positive step is independent of the box size. -/

open Finset Filter Polynomial
noncomputable section
namespace Progressions.PSZ

private lemma trim_bound (d B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (edgeCost d X 1 B : ℝ) ≤ δ/2 * (X:ℝ)^d := by
  cases d with
  | zero =>
    filter_upwards with X
    simp [edgeCost]
    positivity
  | succ n =>
    let C := ((n:ℝ)+1) * (2*B + 1) * 2^n
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (C/(δ/2)))]
      with X hX hx
    have h : C ≤ δ/2 * X := (div_le_iff₀' (by positivity)).mp hx
    have hx' : (X:ℝ)+1 ≤ 2*X := by linarith [show (1:ℝ) ≤ X by exact_mod_cast hX]
    simp only [edgeCost,Nat.succ_sub_one,one_mul]
    push_cast
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx' n)
      (by positivity : 0 ≤ ((n:ℝ)+1)*(2*B+1))).trans
    rw [mul_pow,← mul_assoc,pow_succ' (X:ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Multidimensional polynomial Szemerédi for arbitrary integer vector
polynomials vanishing at zero. -/
theorem polynomial_szemeredi {d k : ℕ} (P : Family d k) (hp : Vanishes P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ X : ℕ in atTop, ∀ A : Finset (Vec d),
      inside A X → δ * (X:ℝ)^d ≤ A.card →
      ∃ x y, inBox P A x y ∧ y ≤ M := by
  classical
  obtain ⟨c,hc,h⟩ := theorem_E hp (δ/2) (half_pos hδ)
  obtain ⟨M,hM,hm⟩ := (h.and (eventually_gt_atTop 0)).exists
  let q : Fin (M+1) × Fin k × Fin d → ℕ :=
    fun ⟨y,j,i⟩ => ((rescale 1 (P j i)).eval (y.val:ℤ)).natAbs
  let B := univ.sup q + 1
  have hb : 0 < B := Nat.succ_pos _
  have hs : Small P 1 M B := by
    intro y hy j i
    have hx := le_sup (f:=q) (mem_univ (⟨y,Nat.lt_succ_of_le (mem_Icc.mp hy).2⟩,j,i))
    change ((rescale 1 (P j i)).eval (y:ℤ)).natAbs ≤ univ.sup q at hx
    rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.lt_succ_of_le hx
  refine ⟨M,hm,?_⟩
  filter_upwards [trim_bound d B hδ,eventually_gt_atTop 0] with X hx hX
  let : NeZero X := ⟨hX.ne'⟩
  intro A ha hmass
  have hi : (interior A X 1 B).card ≤ (points A 1 B 0 X).card := by
    have he : ∀ z : Vec d, remVec 1 z = 0 := fun z => by ext; simp [remVec,Nat.mod_one]
    simpa [he] using fiber_points (X:=X) A Nat.one_pos (by simp : X = X/1) hb 0
  have hA : δ/2 ≤ mass (N:=X) (weight A 1 B 0 1) := by
    rw [weight_mass,mul_one,le_div_iff₀ (by positivity)]
    have ht : (A.card:ℝ) ≤ (interior A X 1 B).card + (edgeCost d X 1 B:ℝ) :=
      by exact_mod_cast trim ha 1 B
    linarith [show ((interior A X 1 B).card:ℝ) ≤ (points A 1 B 0 X).card by exact_mod_cast hi]
  have hu : Bounded (N:=X) (weight A 1 B 0 1) (fun _ => 1) := by
    intro x
    unfold weight
    split <;> simp
  simpa only [one_mul] using extract hp Nat.one_pos hs (hc.trans_le (hM 1 X Nat.one_pos _ hu hA))

end Progressions.PSZ

