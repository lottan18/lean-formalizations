import FunctionFieldBourgain.LLWPartition

/-! # Kuo–Liu–Zhao, Canadian Journal of Mathematics 66 (2014), Theorem 1.1
Lê–Liu–Wooley cite this result for a one-variable system. The published
theorem assumes d≥2 and φ≥2. Put all exponents on the first axis in d=2.
Then the other coordinate is free. The low-degree case is handled separately. -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset
open scoped Classical
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ}
  [Fact p.Prime] {r : ι → ℕ} {s t : ℕ}

def total (j : ℕ × ℕ) := j.1 + j.2

def closedExponents (p : ℕ) (R : Finset (ℕ × ℕ)) :=
  ∀ j ∈ R, ∀ l : ℕ × ℕ, ¬ p ∣ j.1.choose l.1 * j.2.choose l.2 → l ∈ R

def independentExponents (p : ℕ) (R T : Finset (ℕ × ℕ)) :=
  ∀ j : ℕ × ℕ, j ∈ T ↔ (¬(p ∣ j.1 ∧ p ∣ j.2)) ∧
    ∃ ν : ℕ, (p^ν*j.1,p^ν*j.2) ∈ R

def powerPair (j : ℕ × ℕ) (w x : Fin s → F[X]) := ∑ b, w b ^ j.1 * x b ^ j.2

def pairCount (F : Type*) [Field F] [Fintype F] (R : Finset (ℕ × ℕ)) (s t : ℕ) : ℝ :=
  ∑ w ∈ tuples F s t, ∑ u ∈ tuples F s t,
    ∑ x ∈ tuples F s t, ∑ y ∈ tuples F s t,
      if ∀ j ∈ R, powerPair j u y = powerPair j w x then (1:ℝ) else 0

/-- The d=2 instance of Kuo–Liu–Zhao Theorem 1.1. -/
def KLZ (F : Type*) [Field F] [Fintype F] (p : ℕ) : Prop :=
  ∀ R T : Finset (ℕ × ℕ), closedExponents p R → independentExponents p R T →
    2 ≤ T.sup total → ∀ s : ℕ, T.card * (T.sup total + 1) ≤ s →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t →
        pairCount F R s t ≤ C * (Fintype.card F:ℝ)^(((4*s:ℕ) - (∑ j ∈ T, total j:ℕ) + ε)*t)

def axis (j : ℕ) := (j,0)

def axisSystem (p : ℕ) (r : ι → ℕ) := (insert 0 (shadow p r)).image axis

theorem axis_inj : Function.Injective axis := fun _ _ h => congrArg Prod.fst h

omit [Fact p.Prime] in
theorem axis_mem (a b : ℕ) :
    (a,b) ∈ axisSystem p r ↔ (a = 0 ∨ a ∈ shadow p r) ∧ b = 0 := by
  simp [axisSystem,axis]
  grind

theorem axis_closed (p : ℕ) [Fact p.Prime] (r : ι → ℕ) :
    closedExponents p (axisSystem p r) := by
  rintro ⟨a,b⟩ h ⟨u,v⟩ huv
  obtain ⟨ha,rfl⟩ := (axis_mem a b).mp h
  have hu : Below p u a := fun e => huv (dvd_mul_of_dvd_left e _)
  have hv : Below p v 0 := fun e => huv (dvd_mul_of_dvd_right e _)
  refine (axis_mem u v).mpr ⟨?_,Nat.eq_zero_of_le_zero hv.le⟩
  by_cases hz : u = 0
  · exact Or.inl hz
  rcases ha with rfl|ha
  · exact Or.inl (Nat.eq_zero_of_le_zero hu.le)
  obtain ⟨_,i,hi⟩ := mem_shadow.mp ha
  exact Or.inr (mem_shadow.mpr ⟨Nat.pos_of_ne_zero hz,i,hu.trans hi⟩)

theorem strip_pow {a : ℕ} (ha : ¬p ∣ a) (n : ℕ) : strip p (p^n*a) = a := by
  have hp := (Fact.out : p.Prime)
  have ha' : a ≠ 0 := fun h => ha (h.symm ▸ dvd_zero p)
  have hn := pow_pos hp.pos n
  have he : (p^n*a).factorization p = n := by
    rw [Nat.factorization_mul hn.ne' ha',Nat.factorization_pow]
    simp [hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd ha]
  rw [strip,he,Nat.mul_div_cancel_left _ hn]

theorem axis_independent (p : ℕ) [Fact p.Prime] (r : ι → ℕ) :
    independentExponents p (axisSystem p r) ((independent p r).image axis) := by
  have hp := (Fact.out : p.Prime)
  rintro ⟨a,b⟩
  constructor
  · intro h
    obtain ⟨u,hu,h⟩ := mem_image.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    rw [← h]
    refine ⟨fun hh => Nat.not_dvd_ordCompl hp (mem_shadow.mp hj).1.ne' hh.1,
      j.factorization p,?_⟩
    simp only [axis,strip,Nat.ordProj_mul_ordCompl_eq_self,mul_zero]
    exact (axis_mem _ _).mpr ⟨Or.inr hj,rfl⟩
  · rintro ⟨hn,n,h⟩
    obtain ⟨ha,hb⟩ := (axis_mem _ _).mp h
    have he : b = 0 := (mul_eq_zero.mp hb).resolve_left (pow_pos hp.pos n).ne'
    subst b
    have ha' : ¬p ∣ a := fun h => hn ⟨h,dvd_zero _⟩
    rcases ha with ha|ha
    · have hz : a = 0 := (mul_eq_zero.mp ha).resolve_left (pow_pos hp.pos n).ne'
      exact (ha' (hz.symm ▸ dvd_zero _)).elim
    · exact mem_image.mpr ⟨a,mem_image.mpr ⟨_,ha,strip_pow ha' _⟩,rfl⟩

end FunctionFieldBourgain.LLWProof
