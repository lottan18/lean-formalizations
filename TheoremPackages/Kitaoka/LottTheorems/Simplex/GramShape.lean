import LottTheorems.Simplex.CountLower
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef

/-! The fixed-shape hypotheses for the application of Kitaoka's Theorem C.
The determinant of nG is n^k det G and the minimum of nG on nonzero integral
vectors is at least n. -/
namespace LottTheorems.Simplex
noncomputable section

def referenceGram {k d : ℕ} (Δ : Fin (k+1) → Point d) : Matrix (Fin k) (Fin k) ℤ :=
  fun i j => latticeDot (anchoredRows Δ i) (anchoredRows Δ j)

/-- Affine independence of the vertices implies positive definiteness of their
anchored integral Gram matrix over the reals. -/
theorem referenceGram_posDef {k d : ℕ} {Δ : Fin (k+1) → Point d} (hne : Nondegenerate Δ) :
    ((referenceGram Δ).map (Int.cast : ℤ → ℝ)).PosDef := by
  let v (i : Fin (k+1)) : Fin d → ℝ := fun j => Δ i j
  let f (i : Fin k) : {i : Fin (k+1) // i ≠ 0} := ⟨i.succ,Fin.succ_ne_zero i⟩
  have hf : Function.Injective f := fun _ _ e => Fin.succ_injective _ (congrArg Subtype.val e)
  have hl := ((affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hne).comp f hf
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  let u (i : Fin k) : EuclideanSpace ℝ (Fin d) := e (v i.succ-v 0)
  have hli : LinearIndependent ℝ u := hl.map' e.toLinearMap e.ker
  have hgram : ((referenceGram Δ).map (Int.cast : ℤ → ℝ)) = Matrix.gram ℝ u := by
    ext i j
    simp [referenceGram,latticeDot,anchoredRows,u,e,v,Matrix.gram,PiLp.inner_apply,mul_comm]
  rw [hgram]
  exact Matrix.posDef_gram_of_linearIndependent hli

theorem scaled_referenceGram_det {k d : ℕ} (Δ : Fin (k+1) → Point d) (n : ℕ) :
    ((n:ℝ) • (referenceGram Δ).map (Int.cast : ℤ → ℝ)).det =
      (n:ℝ)^k * ((referenceGram Δ).map (Int.cast : ℤ → ℝ)).det := by
  simp

/-- The quadratic value is integral and positive on each nonzero integer vector.
This establishes the minimum lower bound needed in the fixed-shape asymptotic. -/
theorem scaled_referenceGram_min {k d : ℕ} {Δ : Fin (k+1) → Point d} (hne : Nondegenerate Δ)
    (n : ℕ) (x : Fin k → ℤ) (hx : x ≠ 0) :
    (n:ℤ) ≤ (n:ℤ) * (x ⬝ᵥ (referenceGram Δ).mulVec x) := by
  let y : Fin k → ℝ := fun i => x i
  have hy : y ≠ 0 := by
    intro he
    exact hx (funext (fun i => by exact_mod_cast (show (x i : ℝ) = 0 from congrFun he i)))
  have hp := (referenceGram_posDef hne).dotProduct_mulVec_pos (x := y) hy
  have hz : 0 < x ⬝ᵥ (referenceGram Δ).mulVec x := by
    exact_mod_cast (show 0 < (↑(x ⬝ᵥ (referenceGram Δ).mulVec x) : ℝ) by
      simpa [y,Matrix.mulVec,dotProduct] using hp)
  simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ x ⬝ᵥ (referenceGram Δ).mulVec x from hz) (Int.natCast_nonneg n)

/-- Minimum of nG over nonzero integer coefficient vectors, in the convention
of Kitaoka's Theorem C. Its estimate is used only for positive k. -/
def gramMinimum {k d : ℕ} (Δ : Fin (k+1) → Point d) (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ x : Fin k → ℤ, x ≠ 0 ∧ ((n:ℤ) * (x ⬝ᵥ (referenceGram Δ).mulVec x)).toNat = m}

theorem le_gramMinimum {k d : ℕ} {Δ : Fin (k+1) → Point d} (hk : 0 < k) (hne : Nondegenerate Δ)
    (n : ℕ) : n ≤ gramMinimum Δ n := by
  let s := {m : ℕ | ∃ x : Fin k → ℤ, x ≠ 0 ∧ ((n:ℤ)*(x ⬝ᵥ (referenceGram Δ).mulVec x)).toNat = m}
  let x₀ : Fin k → ℤ := fun _ => 1
  have hx₀ : x₀ ≠ 0 := fun h => by have := congrFun h ⟨0,hk⟩; simp [x₀] at this
  have hnon : s.Nonempty := ⟨_,x₀,hx₀,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.sInf_mem hnon
  change n ≤ sInf s
  rw [← he]
  have hh := scaled_referenceGram_min hne n x hx
  omega

/-- The determinant dependence in the main term and error is the fixed power of n
in Lemma 5.1 times a positive constant depending on Δ. -/
theorem scaledGram_determinant_factor {k d : ℕ} {Δ : Fin (k+1) → Point d}
    (hne : Nondegenerate Δ) (n : ℕ) :
    (((n:ℝ) • (referenceGram Δ).map (Int.cast : ℤ → ℝ)).det)^(((d-(k+1):ℕ):ℝ)/2) =
      (((referenceGram Δ).map (Int.cast : ℤ → ℝ)).det)^(((d-(k+1):ℕ):ℝ)/2) *
        (n:ℝ)^(((k*(d-(k+1)):ℕ):ℝ)/2) := by
  rw [scaled_referenceGram_det, Real.mul_rpow (by positivity) (referenceGram_posDef hne).det_pos.le,
    ← Real.rpow_natCast_mul (show 0 ≤ (n:ℝ) by positivity)]
  push_cast
  rw [mul_comm]
  congr 2
  ring

end
end LottTheorems.Simplex
