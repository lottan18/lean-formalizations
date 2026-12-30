import Progressions.BoundedPolynomial

/-! Bounded concatenation for the actual multiaffine slopes at the
narrow parameters, with a common integer multiplier on the fixed sides. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

open Filter PET Reference
variable {m s d H M N V T : ℕ} {a : ℝ}

def selected (N : ℕ) (Q : Slopes s d) (μ : Fin s → Mon) (j : Fin s) :=
  vector N (Q j) (μ j)

theorem extract_PET (m s : ℕ) [NeZero s] (ha : 0 < a) :
    ∃ (K P : ℕ) (η : ℝ), 0 < K ∧ 0 < P ∧ 0 < η ∧
    ∀ H M L N d V : ℕ, ∀ [NeZero N] [NeZero d] [NeZero M] [NeZero L],
      P ≤ H → lengths m H M L →
    ∀ (Q : Slopes s d) (μ : Fin s → Mon), Eligible m V Q → Selection Q μ →
    ∀ f : Box d N → ℝ, Repair.unit f →
      a^(2^s : ℕ) ≤ average (fun x =>
        cubeNorm (Dual.shifts M (variableBox N H m Q) x) f ^ (2^s : ℕ)) →
      η ≤ power (sides L (scaled m K (selected N Q μ))) f := by
  obtain ⟨K,P,η,hK,hP,hη,hb⟩ := extract_many m s (pow_pos ha (2^s : ℕ))
  refine ⟨K,P,η,hK,hP,hη,?_⟩
  intro H M L N d V instN instd instM instL hH hlen Q μ hQ hμ f hf hlarge
  simp_rw [sides_power] at hlarge
  exact hb H M L hH hlen (variableBox N H m Q) (selected N Q μ)
    (variable_extract hQ hμ) f hf hlarge

theorem scaled_concatenation (m s : ℕ) [NeZero m] [NeZero s] (ha : 0 < a) :
    ∃ (K : ℕ) (κ : ℝ), 0 < K ∧ 0 < κ ∧
    ∀ᶠ H : ℕ in atTop, ∀ M N d V : ℕ, ∀ [NeZero N] [NeZero d],
      H^(2*m+1) ≤ M →
    ∀ (Q : Slopes s d) (μ : Fin s → Mon), Eligible m V Q → Selection Q μ →
      Repair.Concatenation M H (variableBox N H m Q)
        (scaled m K (selected N Q μ)) a κ := by
  obtain ⟨K,P,η,hK,hP,hη,hb⟩ := extract_PET m s ha
  refine ⟨K,η/2,hK,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop P] with H hH
  have hh := hP.trans_le hH
  let : NeZero H := ⟨hh.ne'⟩
  let : NeZero (count m s) := ⟨(count_pos m s).ne'⟩
  intro M N d V instN instd hm Q μ hQ hμ f hf hlarge
  let : NeZero M := ⟨((pow_pos hh _).trans_le hm).ne'⟩
  have hl : lengths m H M H := by
    simpa only [lengths,if_neg (NeZero.ne m),pow_succ H (2*m)] using hm
  rw [sides_power]
  exact (half_lt_self hη).trans_le (hb H M H N d V hH hl Q μ hQ hμ f hf hlarge)

/-- The length separation required by multiaffine extraction follows
from the paper's scale choice for every sufficiently large fixed `h`. -/
theorem scales {h : ℕ} (hh : 2*m+1 ≤ h) :
    ∀ᶠ n : ℕ in atTop, (stepLimit h n)^(2*m+1) ≤ stepLimit (h^2) n := by
  filter_upwards [log_large 1] with n hn
  apply Nat.le_floor
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le (by positivity : 0 ≤ Real.log n ^ h)) (2*m+1)).trans
  rw [← pow_mul,pow_two]
  exact pow_le_pow_right₀ hn.le (Nat.mul_le_mul_left h hh)

end Progressions.BoundedSplit
