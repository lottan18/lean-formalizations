import FunctionFieldBourgain.LLWMoment

/-! # Lê–Liu–Wooley, the system of equations in (3.8)
S' is formed by removing all powers of p from shadow exponents.
The characteristic-p Frobenius makes the resulting coordinates sufficient. -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset
open scoped Classical
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ}
  [Fact p.Prime] [CharP F p] {r : ι → ℕ} {i : ι} {s t : ℕ}

def strip (p j : ℕ) := j / p^j.factorization p

/-- LLW (2.6). -/
def independent (p : ℕ) (r : ι → ℕ) := (shadow p r).image (strip p)

def rest (p : ℕ) (r : ι → ℕ) (i : ι) := (independent p r).erase (r i)

/-- LLW (2.7). -/
def weight (p : ℕ) (r : ι → ℕ) := ∑ j ∈ independent p r, j

def order (p : ℕ) (r : ι → ℕ) :=
  (independent p r).card * ((independent p r).sup id + 1)

def tuples (F : Type*) [Field F] [Fintype F] (s t : ℕ) :=
  Fintype.piFinset (fun _ : Fin s => ball F t)

def powerSum (k : ℕ) (w : Fin s → F[X]) := ∑ j, (w j)^k

def others (p : ℕ) (r : ι → ℕ) (i : ι) (w : Fin s → F[X])
    (j : ↥(rest p r i)) := powerSum j.val w

/-- Number of solutions with two ordered s-tuples, as in Theorem 2.5. -/
def J (F : Type*) [Field F] [Fintype F] (p : ℕ) (r : ι → ℕ) (s t : ℕ) : ℝ :=
  ∑ w ∈ tuples F s t, ∑ u ∈ tuples F s t,
    if ∀ j ∈ shadow p r, powerSum j u = powerSum j w then (1:ℝ) else 0

/-- LLW Theorem 2.5 (Kuo–Liu–Zhao). The count is stated in terms of
all equations, with no independence assumption on the shadow. -/
def MeanValue (F : Type*) [Field F] [Fintype F] (p : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] (r : κ → ℕ), Function.Injective r → (∀ i, 0 < r i) →
    ∀ s : ℕ, 0 < s → order p r ≤ s → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t →
        J F p r s t ≤ C * (Fintype.card F : ℝ)^(((2*s:ℕ) - (weight p r:ℝ) + ε)*t)

omit [Fact p.Prime] in
theorem independent_pos {j : ℕ} (hj : j ∈ independent p r) : 0 < j := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  exact Nat.ordCompl_pos _ (mem_shadow.mp hk).1.ne'

theorem independent_mem (hr : ∀ j, 0 < r j) (hi : StarMax p r i) :
    r i ∈ independent p r := by
  refine mem_image.mpr ⟨r i,mem_shadow.mpr ⟨hr i,i,Below.refl _ _⟩,?_⟩
  simp [strip,Nat.factorization_eq_zero_of_not_dvd hi.1]

omit [Fact p.Prime] in
theorem other_mem (hi : StarMax p r i) {j : ℕ} (hj : j ∈ shadow p r) (hne : j ≠ r i) :
    strip p j ∈ rest p r i := by
  refine mem_erase.mpr ⟨?_,mem_image_of_mem _ hj⟩
  intro h
  have he : p^j.factorization p * r i = j := by
    rw [← h]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have hzero : 0 < j.factorization p := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,pow_zero,one_mul] at he
    exact hne he.symm
  exact hi.2.1 _ hzero (he.symm ▸ mem_shadow.mp hj)

omit [Fintype F] in
theorem powerSum_strip (p : ℕ) [Fact p.Prime] [CharP F p] (j : ℕ) (w : Fin s → F[X]) :
    powerSum j w = (powerSum (strip p j) w) ^ p^j.factorization p := by
  rw [← iterateFrobenius_def,powerSum,powerSum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [iterateFrobenius_def,← pow_mul,mul_comm (strip _ _),strip,Nat.ordProj_mul_ordCompl_eq_self]

omit [Fact p.Prime] [CharP F p] in
theorem powerSum_mem {w : Fin s → F[X]} (hw : w ∈ tuples F s t)
    {j : ℕ} (hj : 0 < j) : powerSum j w ∈ ball F (j*t) := by
  rw [mem_ball,← mem_degreeLT]
  apply Submodule.sum_mem
  intro b _
  rw [mem_degreeLT]
  by_cases hz : w b = 0
  · rw [hz,zero_pow hj.ne',degree_zero]; exact WithBot.bot_lt_coe _
  have hx := mem_ball.mp (Fintype.mem_piFinset.mp hw b)
  rw [degree_eq_natDegree hz] at hx
  rw [degree_eq_natDegree (pow_ne_zero _ hz),natDegree_pow]
  exact WithBot.coe_lt_coe.mpr (Nat.mul_lt_mul_of_pos_left (WithBot.coe_lt_coe.mp hx) hj)

theorem J_bound (hi : StarMax p r i) :
    (∑ w ∈ tuples F s t, ∑ u ∈ tuples F s t, if others p r i u = others p r i w ∧
        powerSum (r i) u = powerSum (r i) w then (1:ℝ) else 0) ≤ J F p r s t := by
  apply sum_le_sum
  intro w _
  apply sum_le_sum
  intro u _
  split_ifs with h h' h'
  · exact le_rfl
  · exfalso
    apply h'
    intro j hj
    by_cases he : j = r i
    · rw [he]; exact h.2
    · have ho : powerSum (strip p j) u = powerSum (strip p j) w :=
        congrFun h.1 ⟨_,other_mem hi hj he⟩
      rw [powerSum_strip p j u,powerSum_strip p j w,ho]
  · exact zero_le_one
  · exact le_rfl

/-- The other-coordinate box has q^((κ−k)t) elements. -/
theorem card_rest (F : Type*) [Field F] [Fintype F] (hr : ∀ j, 0 < r j)
    (hi : StarMax p r i) (t : ℕ) :
    (rectangle F (fun j : ↥(rest p r i) => j.val*t)).card * (Fintype.card F)^(r i*t) =
      (Fintype.card F)^(weight p r*t) := by
  rw [rectangle_card,← pow_add,sum_coe_sort (rest p r i) (fun j => j*t),← sum_mul,
    ← add_mul,rest,sum_erase_add _ _ (independent_mem hr hi)]
  rfl

end FunctionFieldBourgain.LLWProof
