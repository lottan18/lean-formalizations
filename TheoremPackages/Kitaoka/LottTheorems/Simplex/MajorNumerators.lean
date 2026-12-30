import LottTheorems.Simplex.MajorArchimedean
import LottTheorems.Simplex.NumeratorDecay
import LottTheorems.Simplex.WeightedMajorMoment

/-! Combining the primitive numerator weights with the analytic cut product.
The modulus indexed by n is n+1 throughout. -/
namespace LottTheorems.Simplex
open MeasureTheory Finset SimplexDensity.LatticeCount
open scoped Classical ENNReal
noncomputable section
variable {K d P N n : ℕ}

def edgeNumerator (d : ℕ) (a : SimplexEdge K → ZMod (n+1)) : ℝ :=
  (modularNumeratorWeight (balancedCutTau K d)
    (fun e => a ((orderedEdgeEquiv K).symm e))).toReal

def edgeNumeratorSum (K d n : ℕ) : ℝ :=
  ∑ a ∈ primitiveNumerators (SimplexEdge K) n, edgeNumerator d a

theorem edgeNumeratorSum_nonneg (K d n : ℕ) : 0 ≤ edgeNumeratorSum K d n :=
  sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem edgeNumeratorSum_le (K d n : ℕ) :
    ENNReal.ofReal (edgeNumeratorSum K d n) ≤
      ∑ a : UnorderedSimplexEdge K → ZMod (n+1), if primitiveNumerator a then
        modularNumeratorWeight (balancedCutTau K d) a else 0 := by
  let f : (SimplexEdge K → ZMod (n+1)) ≃ (UnorderedSimplexEdge K → ZMod (n+1)) :=
    (orderedEdgeEquiv K).arrowCongr (Equiv.refl _)
  have hf (a : SimplexEdge K → ZMod (n+1)) : primitiveNumerator (f a) ↔ primitiveNumerator a := by
    constructor
    · intro h p
      obtain ⟨i,hi⟩ := h p
      exact ⟨(orderedEdgeEquiv K).symm i,hi⟩
    · intro h p
      obtain ⟨i,hi⟩ := h p
      refine ⟨orderedEdgeEquiv K i,?_⟩
      change ¬ p.val ∣ (a ((orderedEdgeEquiv K).symm (orderedEdgeEquiv K i))).val
      simpa only [Equiv.symm_apply_apply] using hi
  have hu : primitiveNumerators (SimplexEdge K) n =
      (univ : Finset (SimplexEdge K → ZMod (n+1))).filter primitiveNumerator := by
    ext a
    simp [primitiveNumerators]
  rw [edgeNumeratorSum,ENNReal.ofReal_sum_of_nonneg (fun a _ => show 0 ≤ edgeNumerator d a from ENNReal.toReal_nonneg),
    hu,sum_filter,← Equiv.sum_comp f]
  apply sum_le_sum
  intro a _
  simp only [hf]
  split
  · exact ENNReal.ofReal_toReal_le
  · exact le_rfl

theorem weighted_primitive_sum (hK : 2 ≤ K) (hd : 4*K+4 ≤ d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ S : Finset ℕ,
      (∑ n ∈ S, ((n:ℝ)+1)^(minorGamma K d) * edgeNumeratorSum K d n) ≤ B := by
  obtain ⟨hη,D,hD,hnum⟩ := modularNumerator_decay hK hd
  let η := (balancedCutTau K d - K)/2
  let γ := minorGamma K d
  have hγη : γ < η := lt_of_le_of_lt (min_le_left _ _) hη
  let r := -1-η+γ
  have hs : Summable (fun n : ℕ => (n:ℝ)^r) :=
    Real.summable_nat_rpow.mpr (by dsimp [r]; linarith)
  have hs' := ((summable_nat_add_iff 1).mpr hs).mul_left D
  refine ⟨∑' n : ℕ, D*((n+1:ℕ):ℝ)^r,tsum_nonneg (fun n => by positivity),fun S => ?_⟩
  apply le_trans _ (hs'.sum_le_tsum S (fun n _ => by positivity))
  refine sum_le_sum fun n _ => ?_
  have he : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hn : edgeNumeratorSum K d n ≤ D*((n+1:ℕ):ℝ)^(-(1+η)) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul hD.le, ← ENNReal.ofReal_rpow_of_pos he, ENNReal.ofReal_natCast]
    exact (edgeNumeratorSum_le K d n).trans (hnum (n+1))
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  refine (mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg he.le γ)).trans_eq ?_
  rw [show r = γ + -(1+η) by dsimp [r]; ring, Real.rpow_add he]
  ring

end
end LottTheorems.Simplex
