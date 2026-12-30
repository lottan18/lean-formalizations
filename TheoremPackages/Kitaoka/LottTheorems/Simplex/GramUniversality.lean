import LottTheorems.Simplex.CountLower
import LottTheorems.Simplex.Geometry
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-! Local representability for a fixed integral dilation of the reference shape.
Clearing Gram–Schmidt denominators once, Lagrange's four-square theorem
supplies an integral realization of each multiple in at most four coordinates
per row. This supplies the solvability requirement for the cited local-density
theorem after a fixed similarity of the reference simplex. -/
namespace LottTheorems.Simplex
open Finset Matrix
noncomputable section

private def blockDot {k : ℕ} (x y : Fin k → Fin 4 → ℤ) : ℤ :=
  ∑ j, x j ⬝ᵥ y j

private theorem exists_four_square_vector (a : ℤ) (ha : 0 ≤ a) :
    ∃ u : Fin 4 → ℤ, u ⬝ᵥ u = a := by
  obtain ⟨b,c,d,e,h⟩ := Nat.sum_four_squares a.toNat
  refine ⟨![(b:ℤ),c,d,e],?_⟩
  simp [dotProduct,Fin.sum_univ_succ]
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  simp only [Nat.cast_add, Nat.cast_pow, Int.toNat_of_nonneg ha] at h'
  linear_combination h'

/-- Uniformly in n, the Gram matrix of k integer rows can be represented after
one fixed square dilation using k four-coordinate blocks. -/
private theorem gram_universality_blocks {k d : ℕ} (V : Fin k → Point d) :
    ∃ D : ℤ, 0 < D ∧ ∀ n : ℕ, ∃ Y : Fin k → Fin k → Fin 4 → ℤ,
      ∀ i j, blockDot (Y i) (Y j) = (n:ℤ)*D^2*(V i ⬝ᵥ V j) := by
  induction k with
  | zero => exact ⟨1,by decide,fun n => ⟨Fin.elim0,fun i => Fin.elim0 i⟩⟩
  | succ k ih =>
    classical
    let z := V 0
    let a : ℤ := if z=0 then 1 else z ⬝ᵥ z
    have ha : 0 < a := by
      by_cases hz : z=0
      · simp [a,hz]
      · rw [show a=z ⬝ᵥ z by simp [a,hz]]
        have hcoord : ∃ s, z s ≠ 0 := by
          by_contra! h
          exact hz (funext (fun j => h j))
        obtain ⟨i,hi⟩ := hcoord
        exact Finset.sum_pos' (fun s _ => mul_self_nonneg (z s)) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
    let t (i : Fin (k+1)) := V i ⬝ᵥ z
    let B (i : Fin (k+1)) := a • V i - t i • z
    have hB0 : B 0 = 0 := by
      change a • z - (z ⬝ᵥ z) • z = 0
      by_cases hz : z=0 <;> simp [a,hz]
    have hsplit (i j : Fin (k+1)) : B i ⬝ᵥ B j + a*t i*t j = a^2*(V i ⬝ᵥ V j) := by
      simp only [B,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,smul_eq_mul]
      rw [dotProduct_comm z (V j)]
      by_cases hz : z = 0
      · simp [a,t,hz]
      · simp only [a,if_neg hz,t]; ring
    obtain ⟨D,hD,hY⟩ := ih (fun i => B i.succ)
    refine ⟨D*a,mul_pos hD ha,?_⟩
    intro n
    obtain ⟨Y,hY'⟩ := hY n
    obtain ⟨u,hu⟩ := exists_four_square_vector ((n:ℤ)*a) (mul_nonneg (Nat.cast_nonneg _) ha.le)
    let old : Fin (k+1) → Fin k → Fin 4 → ℤ := Fin.cons 0 Y
    have hold (i j : Fin (k+1)) : blockDot (old i) (old j) = (n:ℤ)*D^2*(B i ⬝ᵥ B j) := by
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [old,hB0,blockDot]
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp [old,hB0,blockDot]
        · exact hY' i j
    let Ynew (i : Fin (k+1)) : Fin (k+1) → Fin 4 → ℤ := Fin.cons ((D*t i) • u) (old i)
    refine ⟨Ynew,?_⟩
    intro i j
    rw [blockDot,Fin.sum_univ_succ]
    change ((D*t i) • u) ⬝ᵥ ((D*t j) • u) + blockDot (old i) (old j) = _
    rw [smul_dotProduct,dotProduct_smul,hu,hold]
    simp only [smul_eq_mul]
    linear_combination (n:ℤ)*D^2*hsplit i j

private def padVector {b d : ℕ} (h : b ≤ d) (x : Fin b → ℤ) : Point d :=
  let e := finCongr (show d = b+(d-b) by omega)
  fun j => Fin.append x (0 : Fin (d-b) → ℤ) (e j)

private theorem padVector_dot {b d : ℕ} (h : b ≤ d) (x y : Fin b → ℤ) :
    padVector h x ⬝ᵥ padVector h y = x ⬝ᵥ y := by
  let e := finCongr (show d = b+(d-b) by omega)
  let f (j : Fin (b+(d-b))) := Fin.append x (0 : Fin (d-b) → ℤ) j * Fin.append y 0 j
  change (∑ j, f (e j)) = _
  rw [e.sum_comp, Fin.sum_univ_add]
  simp [f,dotProduct]

private def flattenBlocks {k : ℕ} (x : Fin k → Fin 4 → ℤ) (i : Fin (k*4)) : ℤ :=
  x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

private theorem flattenBlocks_dot {k : ℕ} (x y : Fin k → Fin 4 → ℤ) :
    flattenBlocks x ⬝ᵥ flattenBlocks y = blockDot x y := by
  let f := fun i : Fin k × Fin 4 => x i.1 i.2 * y i.1 i.2
  change (∑ j, f (finProdFinEquiv.symm j)) = _
  rw [finProdFinEquiv.symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- Every positive integer multiple of one fixed square multiple of any
integral Gram matrix of k rows is integrally represented in d≥4k variables. -/
theorem scaled_gram_universality {k d : ℕ} (V : Fin k → Point d) (hd : 4*k ≤ d) :
    ∃ D : ℤ, 0 < D ∧ ∀ n : ℕ, ∃ Y : Fin k → Point d, GramRepresentation (fun i => D • V i) Y n := by
  obtain ⟨D,hD,h⟩ := gram_universality_blocks V
  have hdim : k*4 ≤ d := by omega
  refine ⟨D,hD,?_⟩
  intro n
  obtain ⟨Y,hY⟩ := h n
  refine ⟨fun i => padVector hdim (flattenBlocks (Y i)),?_⟩
  intro i j
  change padVector hdim (flattenBlocks (Y i)) ⬝ᵥ padVector hdim (flattenBlocks (Y j)) =
    (n:ℤ)*((D • V i) ⬝ᵥ (D • V j))
  rw [padVector_dot, flattenBlocks_dot, hY, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

theorem similarCopies_scaled_shape {K d : ℕ} (Δ : Fin K → Point d) (A : Finset (Point d))
    {D : ℤ} (hD : 0 < D) : HasSimilarCopy (fun i => dilateTranslate 0 D (Δ i)) A ↔ HasSimilarCopy Δ A := by
  have hD' : 0 < (D:ℝ)^2 := sq_pos_of_pos (by exact_mod_cast hD)
  constructor
  · rintro ⟨z,hz,t,ht,he⟩
    refine ⟨z,hz,t*(D:ℝ)^2,mul_pos ht hD',fun i j => ?_⟩
    simpa [sqDist_dilateTranslate,mul_assoc] using he i j
  · rintro ⟨z,hz,t,ht,he⟩
    refine ⟨z,hz,t/(D:ℝ)^2,div_pos ht hD',fun i j => ?_⟩
    rw [he,sqDist_dilateTranslate,Int.cast_mul,Int.cast_pow,← mul_assoc,div_mul_cancel₀ _ hD'.ne']

/-- An integral reference simplex similar to the original has representatives at
every scale in the same ambient dimension. Reduction of those representatives
gives all finite congruences, including at 2. -/
theorem integrally_represented_similar_shape {k d : ℕ} (Δ : Fin (k+1) → Point d) (hd : 4*k ≤ d) :
    ∃ D : ℤ, 0 < D ∧ (∀ A, HasSimilarCopy (fun i => dilateTranslate 0 D (Δ i)) A ↔ HasSimilarCopy Δ A) ∧
      ∀ n : ℕ, ∃ Y : Fin k → Point d, GramRepresentation (anchoredRows (fun i => dilateTranslate 0 D (Δ i))) Y n := by
  obtain ⟨D,hD,h⟩ := scaled_gram_universality (anchoredRows Δ) hd
  refine ⟨D,hD,fun A => similarCopies_scaled_shape Δ A hD,?_⟩
  have he : anchoredRows (fun i => dilateTranslate 0 D (Δ i)) = fun i => D • anchoredRows Δ i := by
    funext i j
    simp [anchoredRows,dilateTranslate,mul_sub]
  rw [he]
  exact h

end
end LottTheorems.Simplex
