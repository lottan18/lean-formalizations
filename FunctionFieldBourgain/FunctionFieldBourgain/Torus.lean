import FunctionFieldBourgain.Large
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Section 2. A fractional Laurent series α is represented by its
residue functional f ↦ res(fα). Its coefficient of t^(-j-1) is α(X^j).
Integral polynomial parts disappear under all tests. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset
open scoped Classical
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

abbrev Torus (F : Type*) [Field F] := F[X] →ₗ[F] F

def traceCharacter (F : Type*) [Field F] [Fintype F] : AddChar F ℂ :=
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra _ _
  ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom

theorem traceCharacter_ne_one (F : Type*) [Field F] [Fintype F] :
    traceCharacter F ≠ 1 := by
  let : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let : Algebra (ZMod (ringChar F)) F := ZMod.algebra _ _
  obtain ⟨a,ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at ha
  apply AddChar.ne_one_iff.mpr
  refine ⟨a,fun h => ha (ZMod.injective_stdAddChar ?_)⟩
  rw [AddChar.map_zero_eq_one]
  exact h

/-- Coefficient of t⁻¹ in f·a/h for monic h. -/
def frac (a h : F[X]) : Torus F where
  toFun f := ((f*a) %ₘ h).coeff (h.natDegree-1)
  map_add' x y := by simp only [add_mul,add_modByMonic,coeff_add]
  map_smul' t f := by simp only [smul_mul_assoc,smul_modByMonic,coeff_smul,RingHom.id_apply]

omit [Fintype F] in
theorem frac_multiple {h : F[X]} (hh : h.Monic) (a : F[X]) {f : F[X]} (hf : h ∣ f) :
    frac a h f = 0 := by
  change ((f*a) %ₘ h).coeff _ = 0
  have he : (f*a) %ₘ h = 0 %ₘ h :=
    modByMonic_eq_of_dvd_sub hh (by rw [sub_zero]; exact dvd_mul_of_dvd_left hf _)
  simp [he]

def dotResidue (α : ι → Torus F) (x : ι → F[X]) := ∑ i, α i (x i)

def phase (α : ι → Torus F) (x : ι → F[X]) := traceCharacter F (dotResidue α x)

@[simp] theorem phase_zero (α : ι → Torus F) : phase α 0 = 1 := by
  simp [phase,dotResidue]

@[simp] theorem phase_norm (α : ι → Torus F) (x) : ‖phase α x‖ = 1 :=
  AddChar.norm_apply _ _

theorem phase_add (α : ι → Torus F) (x y) :
    phase α (x+y) = phase α x * phase α y := by
  simp [phase,dotResidue,sum_add_distrib,AddChar.map_add_eq_mul]

theorem phase_neg (α : ι → Torus F) (x) :
    phase α (-x) = starRingEnd ℂ (phase α x) := by
  simp only [phase,dotResidue,Pi.neg_apply,map_neg,sum_neg_distrib,AddChar.map_neg_eq_conj]

theorem phase_sub_freq (α β : ι → Torus F) (x) :
    phase (α-β) x = phase β (-x) * phase α x := by
  simp only [phase,dotResidue,Pi.sub_apply,LinearMap.sub_apply,Pi.neg_apply,map_neg,
    sum_neg_distrib,sum_sub_distrib]
  rw [sub_eq_neg_add,AddChar.map_add_eq_mul]

/-- The n initial fractional coefficients are zero, that is, ord α < -n. -/
def Close (n : ℕ) (α : Torus F) := ∀ x ∈ ball F n, α x = 0

def InBox (l : ι → ℕ) (α : ι → Torus F) := ∀ i, Close (l i) (α i)

theorem Close.mono {m n : ℕ} {α : Torus F} (hm : Close m α) (hn : n ≤ m) : Close n α :=
  fun x hx => hm x (mem_ball.mpr ((mem_ball.mp hx).trans_le (WithBot.coe_le_coe.mpr hn)))

theorem rectangle_add {l : ι → ℕ} {x y : ι → F[X]} (hx : x ∈ rectangle F l)
    (hy : y ∈ rectangle F l) : x+y ∈ rectangle F l :=
  Fintype.mem_piFinset.mpr fun i => mem_ball.mpr ((degree_add_le _ _).trans_lt
    (max_lt (mem_ball.mp (Fintype.mem_piFinset.mp hx i))
      (mem_ball.mp (Fintype.mem_piFinset.mp hy i))))

theorem phase_trivial {l : ι → ℕ} {α : ι → Torus F} (h : InBox l α)
    {x : ι → F[X]} (hx : x ∈ rectangle F l) : phase α x = 1 := by
  rw [phase,dotResidue,sum_eq_zero (fun i _ => h i _ (Fintype.mem_piFinset.mp hx i))]
  exact AddChar.map_zero_eq_one _

theorem phase_nontrivial {l : ι → ℕ} {α : ι → Torus F} (h : ¬InBox l α) :
    ∃ x ∈ rectangle F l, phase α x ≠ 1 := by
  unfold InBox Close at h
  push Not at h
  obtain ⟨i,y,hy,hy'⟩ := h
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp (traceCharacter_ne_one F)
  let b := a / α i y
  let x : ι → F[X] := fun j => if j = i then b • y else 0
  refine ⟨x,Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro j
    by_cases hji : j = i
    · subst j
      simp only [x,if_pos rfl]
      exact mem_ball.mpr ((degree_smul_le _ _).trans_lt (mem_ball.mp hy))
    · simp [x,hji]
  · have he : dotResidue α x = a := by
      rw [dotResidue,sum_eq_single i]
      · simp [x,b,div_mul_cancel₀ _ hy']
      · intro j _ hj; simp [x,hj]
      · simp
    rwa [phase,he]

theorem rectangle_card (F : Type*) [Field F] [Fintype F] (l : ι → ℕ) :
    (rectangle F l).card = Fintype.card F ^ (∑ i, l i) := by
  simp only [rectangle,Fintype.card_piFinset,card_ball,prod_pow_eq_pow_sum]

theorem geometric (l : ι → ℕ) (α : ι → Torus F) :
    ((Fintype.card F : ℂ)⁻¹ ^ (∑ i, l i)) * ∑ x ∈ rectangle F l, phase α x =
    if InBox l α then 1 else 0 := by
  split
  · rename_i h
    rw [sum_congr rfl (fun _ hx => phase_trivial h hx),sum_const,nsmul_eq_mul,
      rectangle_card,Nat.cast_pow,mul_one,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
  · rename_i h
    obtain ⟨y,hy,hy'⟩ := phase_nontrivial h
    let S := ∑ x ∈ rectangle F l, phase α x
    have hEq : phase α y * S = S := by
      unfold S
      rw [mul_sum]
      apply sum_nbij' (y+·) (·-y)
      · exact fun _ hx => rectangle_add hy hx
      · intro x hx
        rw [sub_eq_add_neg]
        apply rectangle_add hx
        exact Fintype.mem_piFinset.mpr fun i => by
          simpa using Fintype.mem_piFinset.mp hy i
      · intro x _; abel
      · intro x _; abel
      · intro x _; exact (phase_add _ _ _).symm
    have hs : S = 0 := by
      by_contra hn
      exact hy' (mul_right_cancel₀ hn (hEq.trans (one_mul S).symm))
    rw [show ∑ x ∈ rectangle F l, phase α x = 0 from hs,mul_zero]

end FunctionFieldBourgain
