import LottTheorems.Simplex.KimNormalizationFrameLine
import LottTheorems.Simplex.KimNormalizationFrameVectors

/-! # Separating primitive vectors and multiples

A nonzero vector is specified by a primitive unoriented line, a
positive integer and a sign. This accounts for both the factor two
and the zeta factor in the one-dimensional average. -/

noncomputable section
open MeasureTheory Module Set SimplexDensity.UnimodularSpace
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount
open scoped Pointwise ENNReal
namespace LottTheorems.Simplex.Kim
variable {n : ℕ}

def signedMultiple (m : ℕ) (δ : Bool) : ℤ :=
  if δ then m+1 else -(m+1:ℤ)

theorem signedMultiple_ne (m : ℕ) (δ : Bool) : signedMultiple m δ ≠ 0 := by
  unfold signedMultiple
  split <;> omega

theorem signedMultiple_abs (m : ℕ) (δ : Bool) :
    |(signedMultiple m δ : ℝ)| = (m:ℝ)+1 := by
  unfold signedMultiple
  split <;> simp only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,
    abs_neg,abs_of_pos (by positivity : 0 < (m:ℝ)+1)]

theorem signedMultiple_eq {m l : ℕ} {δ ε : Bool}
    (h : signedMultiple m δ = signedMultiple l ε) : m = l ∧ δ = ε := by
  cases δ <;> cases ε <;> simp [signedMultiple] at * <;> omega

theorem signedMultiple_exists {a : ℤ} (ha : a ≠ 0) :
    ∃ m δ, signedMultiple m δ = a := by
  by_cases h : 0 < a
  · exact ⟨a.toNat - 1,true,by simp [signedMultiple]; omega⟩
  · exact ⟨(-a).toNat - 1,false,by simp [signedMultiple]; omega⟩

def multipleVector : Unit ⊕ (ℕ × Bool × QuotientLattices n 1) → (Fin n → ℤ)
  | .inl _ => 0
  | .inr (m,δ,L) => signedMultiple m δ • lineGenerator L

theorem multipleVector_ne (m : ℕ) (δ : Bool) (L : QuotientLattices n 1) :
    multipleVector (.inr (m,δ,L)) ≠ 0 :=
  smul_ne_zero (signedMultiple_ne m δ) (lineGenerator_ne L)

def multipleVectorEquiv (n : ℕ) : Unit ⊕ (ℕ × Bool × QuotientLattices n 1) ≃ (Fin n → ℤ) :=
  Equiv.ofBijective multipleVector (by
    constructor
    · rintro (⟨⟩|⟨m,δ,L⟩) (⟨⟩|⟨l,ε,K⟩) h
      · rfl
      · exact (multipleVector_ne l ε K h.symm).elim
      · exact (multipleVector_ne m δ L h).elim
      · have hm : multipleVector (.inr (m,δ,L)) ∈ L.val :=
          L.val.smul_mem _ (lineGenerator_mem L)
        have hl : multipleVector (.inr (l,ε,K)) ∈ K.val :=
          K.val.smul_mem _ (lineGenerator_mem K)
        rw [← h] at hl
        have he := line_unique (multipleVector_ne m δ L) hm hl
        subst K
        have he' : signedMultiple m δ = signedMultiple l ε :=
          smul_left_injective ℤ (lineGenerator_ne L) h
        obtain ⟨rfl,rfl⟩ := signedMultiple_eq he'
        rfl
    · intro z
      by_cases hz : z = 0
      · exact ⟨.inl (),hz.symm⟩
      obtain ⟨L,hL⟩ := exists_line hz
      obtain ⟨a,ha⟩ := lineGenerator_repr L hL
      obtain ⟨m,δ,hm⟩ := signedMultiple_exists (show a ≠ 0 from fun h =>
        hz (by rw [← ha,h,zero_smul]))
      exact ⟨.inr (m,δ,L),by rw [multipleVector,hm,ha]⟩)

theorem vectorCount_multiples (x : RealSL n) {H : ℝ} (hH : 0 ≤ H) :
    vectorCount H x = 1 + 2 * ∑' m : ℕ, quotientCount 1 (H / ((m:ℝ)+1)) x := by
  rw [vectorCount_eq_tsum,← (multipleVectorEquiv n).tsum_eq,
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  have hin (m : ℕ) (δ : Bool) (L : QuotientLattices n 1) :
      ‖vectorAt x (multipleVectorEquiv n (.inr (m,δ,L)))‖ ≤ H ↔
        kimHeight L.val x ≤ H / ((m:ℝ)+1) := by
    change ‖vectorAt x (signedMultiple m δ • lineGenerator L)‖ ≤ H ↔ _
    rw [line_multiple_norm,signedMultiple_abs,le_div_iff₀' (by positivity)]
  have h0 : (∑' u : Unit, if ‖vectorAt x (multipleVectorEquiv n (.inl u))‖ ≤ H
      then (1:ℝ≥0∞) else 0) = 1 := by
    have hz (u : Unit) : multipleVectorEquiv n (.inl u) = 0 := rfl
    simp [tsum_fintype,hz,hH]
  rw [h0,ENNReal.tsum_prod',← ENNReal.tsum_mul_left]
  congr 1
  apply tsum_congr
  intro m
  rw [ENNReal.tsum_prod',tsum_bool,two_mul]
  simp only [hin,quotientCount]

end LottTheorems.Simplex.Kim
