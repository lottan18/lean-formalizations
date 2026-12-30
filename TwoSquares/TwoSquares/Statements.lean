import TwoSquares.Fourier

/-!
# Fan–Lott, arXiv 2606.29185v2, Theorem 1.1 and Corollary 1.2
The circle variable is represented by a real argument. The frequencies are
integers. The proof of the implication follows Appendix A, with period 2N+1.
-/

open Finset
noncomputable section
namespace TwoSquares

def Representable (d : ℕ) : Prop := ∃ x y : ℤ, (d : ℤ) = x ^ 2 + y ^ 2

open scoped Classical in
def spectrum (N : ℕ) : Finset ℕ := (Icc 1 N).filter Representable

theorem mem_spectrum {N d : ℕ} :
    d ∈ spectrum N ↔ (1 ≤ d ∧ d ≤ N) ∧ Representable d := by
  classical
  simp [spectrum]

def phase (d : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (d : ℝ) * θ : ℝ) : ℂ) * Complex.I)

def cosine (d : ℕ) (θ : ℝ) : ℝ := Real.cos (2 * Real.pi * (d : ℝ) * θ)

theorem phase_re (d : ℕ) (θ : ℝ) : (phase d θ).re = cosine d θ :=
  Complex.exp_ofReal_mul_I_re _

@[simp] theorem cosine_zero (d : ℕ) : cosine d 0 = 1 := by simp [cosine]

theorem re_transform (s : Finset ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    (∑ d ∈ s, (c d : ℂ) * phase d θ).re = ∑ d ∈ s, c d * cosine d θ := by
  simp [Complex.re_sum, Complex.mul_re, phase_re]

structure Witness (N : ℕ) (η : ℝ) (c : ℕ → ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ c d
  supported : ∀ d, d ∉ spectrum N → c d = 0
  mass : ∑ d ∈ spectrum N, c d = 1
  estimate : ∀ θ : ℝ, -η ≤ (∑ d ∈ spectrum N, (c d : ℂ) * phase d θ).re

def PowerSaving : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ c, Witness N (C * (N : ℝ) ^ (-(1/8 : ℝ) + ε)) c

def Avoids (N : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ d ∈ spectrum N, x ≠ y + d

def Sarkozy : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ A : Finset ℕ, A ⊆ Icc 1 N → Avoids N A →
      (A.card : ℝ) ≤ C * (N : ℝ) ^ ((7/8 : ℝ) + ε)

/-- Finite bound in Appendix A, before absorption of the factor 2N+1. -/
theorem card_bound {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hf : Avoids N A) {η : ℝ} (hη : 0 ≤ η) {c : ℕ → ℝ} (hw : Witness N η c) :
    (A.card : ℝ) ≤ (2 * (N : ℝ) + 1) * η := by
  let L := 2 * N + 1
  let P (θ : ℝ) := η + ∑ d ∈ spectrum N, c d * cosine d θ
  have hp (θ : ℝ) : 0 ≤ P θ := by
    have h := hw.estimate θ
    rw [re_transform] at h
    dsimp [P]
    linarith
  let F (j : ZMod L) := P ((j.val : ℝ) / L) * Complex.normSq (indicatorSum A j)
  have hn (j : ZMod L) : 0 ≤ F j := mul_nonneg (hp _) (Complex.normSq_nonneg _)
  have hs : F 0 ≤ ∑ j, F j := single_le_sum (fun j _ ↦ hn j) (mem_univ 0)
  have h0 : F 0 = (η + 1) * ((A.card : ℝ) * A.card) := by
    simp [F, P, hw.mass, indicatorSum, Complex.normSq_natCast]
  have hid : ∑ j, F j = (2 * (N : ℝ) + 1) * η * A.card :=
    weighted_fourier_identity N A hA (spectrum N) id c
      (fun _ hd ↦ (mem_spectrum.mp hd).1.2) hf η
  rw [h0, hid] at hs
  by_cases h : A.card = 0
  · rw [h, Nat.cast_zero]
    positivity
  apply le_of_mul_le_mul_right _ (by exact_mod_cast Nat.pos_of_ne_zero h : 0 < (A.card : ℝ))
  exact (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ η + 1)).trans hs

/-- Theorem 1.1 implies Corollary 1.2. -/
theorem sarkozy_of_powerSaving (h : PowerSaving) : Sarkozy := by
  intro ε hε
  obtain ⟨C, hC, hw⟩ := h ε hε
  refine ⟨3 * C, by positivity, ?_⟩
  intro N hN A hA hf
  obtain ⟨c, hc⟩ := hw N hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have he : (N : ℝ) ^ ((7/8 : ℝ) + ε) = N * (N : ℝ) ^ (-(1/8 : ℝ) + ε) := by
    rw [show (7/8 : ℝ) + ε = 1 + (-(1/8 : ℝ) + ε) by ring,
        Real.rpow_add hpos, Real.rpow_one]
  rw [he]
  calc
    _ ≤ _ := card_bound hA hf (by positivity) hc
    _ ≤ (3 * (N : ℝ)) * (C * (N : ℝ) ^ (-(1/8 : ℝ) + ε)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end TwoSquares
