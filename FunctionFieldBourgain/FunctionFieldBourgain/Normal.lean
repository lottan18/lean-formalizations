import FunctionFieldBourgain.Basic

/-! Section 4. Group the monomials by the part of the exponent prime
to the characteristic and absorb constant terms in the test function. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset MeasureTheory
open scoped ENNReal
variable {F ι Ω : Type*} [Field F] [Fintype F] [Fintype ι] [MeasurableSpace Ω]
  {μ : Measure Ω} {p : ℕ} [Fact p.Prime] [CharP F p]

def exponents (p D : ℕ) := (Icc 1 D).filter (fun r => p.Coprime r)

omit [Fact p.Prime] in
theorem exponents_pos {D : ℕ} (i : exponents p D) : 0 < i.val :=
  (mem_Icc.mp (mem_filter.mp i.property).1).1

omit [Fact p.Prime] in
theorem exponents_coprime {D : ℕ} (i : exponents p D) : p.Coprime i.val :=
  (mem_filter.mp i.property).2

def freePart (p : ℕ) [Fact p.Prime] {D : ℕ} (i : Fin D) : exponents p D :=
  ⟨(i.val+1)/p^((i.val+1).factorization p),
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ordCompl_pos p (Nat.succ_ne_zero _),
      (Nat.ordCompl_le _ _).trans i.isLt⟩,
      Nat.coprime_ordCompl (Fact.out : p.Prime) (Nat.succ_ne_zero _)⟩⟩

def maxPower (P : ι → Polynomial F[X]) := max 1 (univ.sup fun i => (P i).natDegree)

def collect (p : ℕ) [Fact p.Prime] [CharP F p] (P : ι → Polynomial F[X]) :
    (↥(exponents p (maxPower P)) → F[X]) →+ (ι → F[X]) where
  toFun a j := ∑ i : Fin (maxPower P),
    (P j).coeff (i.val+1) * (a (freePart p i)) ^ (p ^ (i.val+1).factorization p)
  map_zero' := by
    funext j
    refine sum_eq_zero fun i _ => ?_
    rw [Pi.zero_apply,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),mul_zero]
  map_add' := by
    intro a b
    funext j
    simp only [Pi.add_apply,add_pow_char_pow _ _ p,mul_add,sum_add_distrib]

def constantPart (P : ι → Polynomial F[X]) (j : ι) := (P j).coeff 0

omit [Fintype F] in
theorem evalCurve_normal (P : ι → Polynomial F[X]) (f : F[X]) :
    evalCurve P f = constantPart P +
      collect p P (momentCurve (fun i : exponents p (maxPower P) => i.val) f) := by
  funext j
  have hn : (P j).natDegree < maxPower P + 1 :=
    Nat.lt_succ_of_le ((le_sup (f:=fun i => (P i).natDegree) (mem_univ j)).trans (le_max_right _ _))
  have he : (P j).eval f =
      ∑ i ∈ range (maxPower P + 1), (P j).coeff i * f^i := by
    conv_lhs => rw [(P j).as_sum_range_C_mul_X_pow' hn]
    simp [eval_finsetSum]
  rw [evalCurve, he,sum_range_succ',add_comm,pow_zero,mul_one,Pi.add_apply,constantPart]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  dsimp only [collect,AddMonoidHom.coe_mk,ZeroHom.coe_mk,momentCurve,freePart]
  rw [← pow_mul,mul_comm _ (p ^ _),Nat.ordProj_mul_ordCompl_eq_self]

theorem normal_form (T : Action (ι → F[X]) μ) (P : ι → Polynomial F[X]) :
    ∃ S : Action (↥(exponents p (maxPower P)) → F[X]) μ,
      ∀ g : Ω → ℂ, T.average (evalCurve P) g =
        S.average (momentCurve (fun i => i.val)) (g ∘ T.act (constantPart P)) := by
  refine ⟨T.pull (collect p P),fun g => ?_⟩
  funext n x
  unfold Action.average
  congr 1
  apply sum_congr rfl
  intro f _
  rw [evalCurve_normal (p:=p),T.add]
  rfl

end FunctionFieldBourgain
