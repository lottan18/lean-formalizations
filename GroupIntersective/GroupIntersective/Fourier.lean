import GroupIntersective.Markov
import GroupIntersective.Rice

/-! Fourier conventions, the level-d input (Theorem A), the extracted
progression statement of Lemma 5.4, and the smooth cutoff in Lemma 8.1.
The conditions on a numerator in Theorem A mean q ∤ a for each
selected modulus, including composite ones. -/
noncomputable section
open Finset Polynomial Real MeasureTheory
open scoped Classical ContDiff
namespace GroupIntersective

theorem dvd_scale {h : ℤ[X]} (hi : IsIntersective h) {q : ℕ} (hq : 0 < q) :
    q ∣ scale hi q := by
  rw [scale_eq]
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization hq.ne']
  apply prod_dvd_prod_of_dvd
  exact fun p hp => pow_dvd_pow _ (Nat.le_mul_of_pos_right _
    (multiplicity_pos hi (Nat.prime_of_mem_primeFactors hp)))

theorem scale_upper {h : ℤ[X]} (hi : IsIntersective h) {q : ℕ} (hq : 0 < q) :
    scale hi q ≤ q ^ h.natDegree := by
  rw [scale_eq]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hq.ne',← prod_pow]
  apply prod_le_prod'
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [← pow_mul]
  exact pow_le_pow_right₀ (Nat.prime_of_mem_primeFactors hp).one_le
    (Nat.mul_le_mul_left _ (multiplicity_le hi p))

def fourierSum (s : Finset ℤ) (f : ℤ → ℂ) (θ : ℝ) :=
  ∑ n ∈ s, f n * e (-(n:ℝ)*θ)

def balanced (A : Finset ℤ) (X : ℝ) (n : ℤ) : ℂ :=
  (if n ∈ A then (1:ℂ) else 0) - (density A X:ℂ)

def modulus (S : Finset ℕ) := ∏ q ∈ S, q

def numerators (S : Finset ℕ) :=
  (range (modulus S)).filter fun a => ∀ q ∈ S, ¬ q ∣ a

def levelEnergy (f : ℤ → ℂ) (X : ℝ) (Q : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ S ∈ Q.powersetCard d, ∑ a ∈ numerators S,
    ‖fourierSum (box X) f ((a:ℝ)/modulus S)‖^2

def arithmeticFiber (X : ℝ) (S : Finset ℕ) (r : ℤ) :=
  (box X).filter fun x => x ≡ r [ZMOD (modulus S:ℤ)]

/-- Green–Sawhney's arithmetic level-d inequality, Theorem A. -/
def Theorem_A : Prop :=
  ∀ (α X : ℝ) (Q : Finset ℕ) (d : ℕ) (f : ℤ → ℂ),
    0 < α → α < 1/2 → 1 ≤ X → 2 * X^(-(1:ℝ)/2) < α →
    (∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ X^(1/(32 * loss α))) →
    (↑Q : Set ℕ).Pairwise Nat.Coprime →
    1 ≤ d → (d:ℝ) ≤ loss α / 128 → (∀ x ∈ box X, ‖f x‖ ≤ 1) →
    levelEnergy f X Q d ≤ α^2*X^2*(2^13 * loss α/d)^d ∨
      ∃ (S : Finset ℕ) (r : ℤ), S ⊆ Q ∧ 1 ≤ S.card ∧ (S.card:ℝ) ≤ 2*loss α ∧
        let P := arithmeticFiber X S r
        2^S.card * α < (∑ x ∈ P, ‖f x‖) / P.card

def Lemma_5_4 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (h : ℤ[X]) (hi : IsIntersective h) (X : ℝ) (A : Finset ℤ)
    (η : ℝ) (q : ℕ) (ξ : ℝ), 1 ≤ X → A ⊆ box X → 0 < η → η < 1 → 0 < q →
    let α := density A X
    let F := fourierSum (box X) (balanced A X)
    ((∃ a : ℤ, η * α * X ≤ ‖F (a / (q:ℝ) + ξ)‖) ∨
      (3 * (q:ℝ) ≤ X ∧ η * α^2 * X^2 ≤ ∑ a ∈ range q, ‖F (a / (q:ℝ) + ξ)‖^2)) →
    ∃ (x : ℤ) (n : ℕ), 0 < n ∧ Progression X x (scale hi q) n ∧
      c * η * X / ((scale hi q:ℝ) * max 1 (|ξ| * X)) ≤ n ∧
      (1+η/20)*α ≤ density (pullback A x (scale hi q) n) n

def transform (w : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ u : ℝ, (w u:ℂ) * e (-t*u)

structure SmoothWeight (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  range : ∀ x, w x ∈ Set.Icc (0:ℝ) 1
  support : Function.support w ⊆ Set.Icc 0 1
  lower : ∀ x ∈ Set.Icc ((1:ℝ)/4) (3/4), 1/2 ≤ w x
  decay : ∃ C : ℝ, 0 < C ∧ ∀ t, ‖transform w t‖ ≤ C * exp (-Real.sqrt (|t|/2))

def Lemma_8_1 : Prop := ∃ w : ℝ → ℝ, SmoothWeight w

end GroupIntersective
