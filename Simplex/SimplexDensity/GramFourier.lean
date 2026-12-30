import SimplexDensity.AmbientCount
import SimplexDensity.Fourier

/-! # Finite Gram representation counts and their exact Fourier coefficients

This begins the independent representation-theoretic development needed for
Kitaoka's input. The identities below do not assert its asymptotic lower bound.
-/

noncomputable section
open scoped BigOperators Classical
open MeasureTheory
namespace SimplexDensity

abbrev GramIndex (k : ℕ) := {p : Fin k × Fin k // p.1 ≤ p.2}

def gramVector {k d : ℕ} (m : Fin k → Point d) : GramIndex k → ℤ :=
  fun e => integerDot (m e.val.1) (m e.val.2)

def templateGramVector {k d : ℕ} (v : Configuration (k + 1) d) : GramIndex k → ℤ :=
  fun e => anchoredGram v e.val.1 e.val.2

theorem gram_equations_iff {k d : ℕ} (v : Configuration (k + 1) d)
    (n : ℤ) (m : Fin k → Point d) :
    (∀ i j, integerDot (m i) (m j) = n * anchoredGram v i j) ↔
      gramVector m - n • templateGramVector v = 0 := by
  constructor
  · intro h
    ext e
    simp [gramVector, templateGramVector, h]
  · intro h i j
    have he (a b : Fin k) (hab : a ≤ b) :
        integerDot (m a) (m b) = n * anchoredGram v a b := by
      have hh := congrFun h ⟨(a, b), hab⟩
      simpa [gramVector, templateGramVector, sub_eq_zero] using hh
    rcases le_total i j with hij | hji
    · exact he i j hij
    · have hdot (x y : Point d) : integerDot x y = integerDot y x := by
        unfold integerDot
        exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      simpa only [hdot (m j) (m i), anchoredGram, hdot (v j.succ - v 0) (v i.succ - v 0)]
        using he j i hji

def gramRepresentationRadius {k d : ℕ} (v : Configuration (k + 1) d) (n : ℤ) : ℕ :=
  (n.natAbs + 1) * (1 + ∑ i : Fin k, (squaredDistance (v i.succ) (v 0)).toNat)

theorem gramRepresentationRadius_pos {k d : ℕ} (v : Configuration (k + 1) d) (n : ℤ) :
    0 < gramRepresentationRadius v n := by unfold gramRepresentationRadius; positivity

theorem gramRepresentation_coordinate_bound_all {k d : ℕ}
    {v : Configuration (k + 1) d} {n : ℤ} (m : GramRepresentations v n)
    (i : Fin k) (j : Fin d) : |m.val i j| ≤ (gramRepresentationRadius v n : ℤ) := by
  have hsq := gramRepresentation_coordinate_sq m i j
  let D := 1 + ∑ a : Fin k, (squaredDistance (v a.succ) (v 0)).toNat
  have hdist : squaredDistance (v i.succ) (v 0) ≤ (D : ℤ) := by
    have hs₀ : (squaredDistance (v i.succ) (v 0)).toNat ≤
        ∑ a : Fin k, (squaredDistance (v a.succ) (v 0)).toNat :=
      Finset.single_le_sum (f := fun a : Fin k => (squaredDistance (v a.succ) (v 0)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hs : (squaredDistance (v i.succ) (v 0)).toNat ≤ D := by dsimp [D]; omega
    have hh : ((squaredDistance (v i.succ) (v 0)).toNat : ℤ) ≤ (D : ℤ) := by exact_mod_cast hs
    simpa [Int.toNat_of_nonneg (squaredDistance_nonneg _ _)] using hh
  have hn : n ≤ (n.natAbs + 1 : ℕ) := by
    have h : n ≤ (n.natAbs : ℤ) := Int.le_natAbs
    exact h.trans (by exact_mod_cast (Nat.le_succ n.natAbs))
  have hp : n * squaredDistance (v i.succ) (v 0) ≤ (gramRepresentationRadius v n : ℤ) := by
    change n * squaredDistance (v i.succ) (v 0) ≤ (((n.natAbs + 1) * D : ℕ) : ℤ)
    rw [Nat.cast_mul]
    exact mul_le_mul hn hdist (squaredDistance_nonneg _ _) (by positivity)
  have hB : (1 : ℤ) ≤ gramRepresentationRadius v n := by
    exact_mod_cast gramRepresentationRadius_pos v n
  have hBsquare : (gramRepresentationRadius v n : ℤ) ≤ (gramRepresentationRadius v n : ℤ) ^ 2 := by
    nlinarith
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  simpa only [sq_abs] using hsq.trans (hp.trans hBsquare)

def symmetricPointBox (d B : ℕ) : Finset (Point d) :=
  Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) (B : ℤ)

def gramMatrixBox (k d B : ℕ) : Finset (Fin k → Point d) :=
  Fintype.piFinset fun _ => symmetricPointBox d B

theorem gramRepresentation_mem_box {k d : ℕ} {v : Configuration (k + 1) d} {n : ℤ}
    (m : GramRepresentations v n) : m.val ∈ gramMatrixBox k d (gramRepresentationRadius v n) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Fintype.mem_piFinset.mpr
  intro j
  exact Finset.mem_Icc.mpr (abs_le.mp (gramRepresentation_coordinate_bound_all m i j))

abbrev BoundedGramRepresentations {k d : ℕ} (v : Configuration (k + 1) d) (n : ℤ) :=
  {m : gramMatrixBox k d (gramRepresentationRadius v n) //
    gramVector m.val - n • templateGramVector v = 0}

def gramRepresentationsEquivBounded {k d : ℕ} (v : Configuration (k + 1) d) (n : ℤ) :
    GramRepresentations v n ≃ BoundedGramRepresentations v n where
  toFun m := ⟨⟨m.val, gramRepresentation_mem_box m⟩, (gram_equations_iff v n m.val).mp m.property⟩
  invFun m := ⟨m.val.val, (gram_equations_iff v n m.val.val).mpr m.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finiteness for every integer scale, without using a representation lower
bound, nondegeneracy, or a sufficiently-large-scale assumption. -/
theorem gramRepresentations_finite {k d : ℕ} (v : Configuration (k + 1) d) (n : ℤ) :
    Finite (GramRepresentations v n) :=
  Finite.of_equiv (BoundedGramRepresentations v n) (gramRepresentationsEquivBounded v n).symm

end SimplexDensity
