import GroupIntersective.CRT

/-! Both inputs of Rice's Theorem B, and the proof of Lemma 7.4
using only part (i). The two Rice bounds are stated as predicates. -/
noncomputable section
open Polynomial Finset Real
open scoped Classical
namespace GroupIntersective
variable {h : ℤ[X]} (hi : IsIntersective h)

def Theorem_B_i : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℕ) (U : ℝ) (a : ℤ) (q : ℕ),
    0 < ℓ → 2 ≤ U → 0 < q → IsCoprime a (q:ℤ) →
    let S := ‖completeSum (auxiliary hi ℓ) U a q‖
    ((q:ℝ) ≤ U → S ≤ C * (q:ℝ)^((1:ℝ)/2 + ε)) ∧
    (U ≤ (q:ℝ) → S ≤ C * (q:ℝ)^(1 - 1/(h.natDegree:ℝ) + ε))

def weylSum (f : ℤ[X]) (U N θ : ℝ) : ℂ :=
  ∑ n ∈ (Icc 1 ⌊N⌋).filter (W f U), e (θ * (f.eval n:ℤ))

def weylLoss (k : ℕ) (b : ℝ) (q : ℕ) (N U Z : ℝ) : ℝ :=
  N * (log U)^(exp 1 * k) *
    (exp (-log Z / log U) +
      (b * log (b*q*N)^(k^2) *
        ((q:ℝ)⁻¹ + Z/N + q * Z^k / (b*N^k)))^(((2:ℝ)^k)⁻¹))

def Theorem_B_ii : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℕ) (N U Z θ : ℝ) (a : ℤ) (q : ℕ),
    0 < ℓ → 2 ≤ N → 2 ≤ U → 2 ≤ Z → 0 < q → IsCoprime a (q:ℤ) →
    |θ - a / (q:ℝ)| < ((q:ℝ)^2)⁻¹ →
    ‖weylSum (auxiliary hi ℓ) U N θ‖ ≤ C *
      weylLoss h.natDegree (auxiliary hi ℓ).leadingCoeff q N U Z

def completeExponent (k : ℕ) (ε U : ℝ) (q : ℕ) : ℝ :=
  if (q:ℝ) ≤ U then (1:ℝ)/2 + ε else 1 - 1/(k:ℝ) + ε

theorem completeExponent_mono {k n Q : ℕ} (hk : 2 ≤ k) {ε U : ℝ} (he : 0 < ε)
    (hn : 0 < n) (hle : n ≤ Q) :
    (n:ℝ)^completeExponent k ε U n ≤ (Q:ℝ)^completeExponent k ε U Q := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hx : (1:ℝ)/2 ≤ 1 - 1/(k:ℝ) := by
    linarith [one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num) hk']
  have hh : (n:ℝ) ≤ Q := by exact_mod_cast hle
  apply le_trans (b := (n:ℝ)^completeExponent k ε U Q)
  · apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    unfold completeExponent
    split_ifs <;> linarith
  · apply Real.rpow_le_rpow (by positivity) hh
    unfold completeExponent
    split <;> linarith

theorem lemma_7_4 (hk : 2 ≤ h.natDegree) (hB : Theorem_B_i hi) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (ℓ : ℕ) (U : ℝ) (a : ℤ) (q : ℕ),
      0 < ℓ → 2 ≤ U → 0 < q → IsCoprime a (q:ℤ) →
      let f := auxiliary hi ℓ
      let Q := sharp f U q
      let A := a * (correction f U q:ℤ)
      ‖completeSum f U A Q‖ ≤ D * (Q:ℝ)^completeExponent h.natDegree ε U Q := by
  obtain ⟨M,hM,hbound⟩ := equation_7_5 hi hk
  obtain ⟨C,hC,hRice⟩ := hB ε he
  refine ⟨M*C,by positivity,?_⟩
  intro ℓ U a q hℓ hU hq ha f Q A
  let m := raisedPart f U q
  let n := unchangedPart f U q
  have hm : 0 < m := raised_pos f U q
  have hn : 0 < n := unchanged_pos hq
  have hQ : m*n = Q := raised_mul_unchanged hq
  have hle : n ≤ Q := by rw [← hQ]; exact Nat.le_mul_of_pos_left _ hm
  obtain ⟨b,hb,ht⟩ := equation_7_8 (raised_coprime_unchanged hq) hm hn f U A (coprime_lift hq ha)
  rw [hQ] at ht
  have hbnd := hRice ℓ U b n hℓ hU hn hb
  have hs : ‖completeSum f U b n‖ ≤ C * (n:ℝ)^completeExponent h.natDegree ε U n := by
    unfold completeExponent
    split
    · exact hbnd.1 (by assumption)
    · exact hbnd.2 (by linarith)
  apply ht.trans
  rw [mul_assoc]
  exact mul_le_mul (by exact_mod_cast hbound ℓ hℓ U q)
    (hs.trans (mul_le_mul_of_nonneg_left (completeExponent_mono hk he hn hle) hC.le))
    (norm_nonneg _) (by positivity)

end GroupIntersective
