import FunctionFieldSarkozy.Statements
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Sections 3 and 4. Finite Laurent coefficients and orthogonality

At degree ≤ N, only the coefficients of t^(-i-1), 0 ≤ i ≤ N, of the
circle variable enter the residue. These are the coefficients of the
numerator g modulo t^(N+1), in reverse order. We use these exact coordinates.
-/
namespace FunctionFieldSarkozy
open Polynomial Finset
open scoped ComplexConjugate Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N : ℕ}

abbrev Frequencies (K : Type*) (N : ℕ) := Fin (N+1) → K

/-- All polynomials in the support box, including zero. -/
def box (K : Type*) [Field K] [Fintype K] (N : ℕ) : Finset K[X] :=
  univ.image (fun c : Frequencies K N => ((degreeLTEquiv K (N+1)).symm c).val)

theorem mem_box {f : K[X]} : f ∈ box K N ↔ f.natDegree ≤ N := by
  have he : f ∈ degreeLT K (N+1) ↔ f.natDegree ≤ N := by
    by_cases h : f = 0
    · simp [h]
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt h]
    omega
  rw [← he]
  constructor
  · intro h
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    exact Subtype.property _
  · intro h
    let x : degreeLT K (N+1) := ⟨f,h⟩
    exact mem_image.mpr ⟨degreeLTEquiv K _ x,mem_univ _,congrArg Subtype.val
      ((degreeLTEquiv K _).symm_apply_apply x)⟩

theorem card_box (K : Type*) [Field K] [Fintype K] (N : ℕ) :
    (box K N).card = (Fintype.card K)^(N+1) := by
  rw [box,card_image_of_injective]
  · simp [Frequencies]
  exact Subtype.val_injective.comp (degreeLTEquiv K _).symm.injective

def residue (f : K[X]) (g : Frequencies K N) : K :=
  ∑ i : Fin (N+1), f.coeff i * g i

def phase (ψ : AddChar K ℂ) (f : K[X]) (g : Frequencies K N) : ℂ := ψ (residue f g)

omit [Fintype K] in
@[simp] theorem phase_zero (ψ : AddChar K ℂ) (f : K[X]) :
    phase ψ f (0 : Frequencies K N) = 1 := by simp [phase,residue]

omit [Fintype K] in
@[simp] theorem zero_phase (ψ : AddChar K ℂ) (g : Frequencies K N) :
    phase ψ 0 g = 1 := by simp [phase,residue]

omit [Fintype K] in
theorem phase_add (ψ : AddChar K ℂ) (f h : K[X]) (g : Frequencies K N) :
    phase ψ (f+h) g = phase ψ f g * phase ψ h g := by
  simp [phase,residue,add_mul,sum_add_distrib,AddChar.map_add_eq_mul]

theorem phase_neg (ψ : AddChar K ℂ) (f : K[X]) (g : Frequencies K N) :
    phase ψ (-f) g = conj (phase ψ f g) := by
  simp [phase,residue,AddChar.map_neg_eq_conj]

omit [Fintype K] in
theorem phase_add_right (ψ : AddChar K ℂ) (f : K[X]) (g h : Frequencies K N) :
    phase ψ f (g+h) = phase ψ f g * phase ψ f h := by
  simp [phase,residue,mul_add,sum_add_distrib,AddChar.map_add_eq_mul]

/-- Orthogonality over the quotient by t^(N+1). -/
theorem orthogonal {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {f : K[X]} (hf : f.natDegree ≤ N) :
    ∑ g : Frequencies K N, phase ψ f g = if f = 0 then ((Fintype.card K:ℂ)^(N+1)) else 0 := by
  split
  · next h => simp [h,Frequencies]
  next h =>
    let i : Fin (N+1) := ⟨f.natDegree,by omega⟩
    have hi : f.coeff i ≠ 0 := leadingCoeff_ne_zero.mpr h
    obtain ⟨x,hx⟩ := AddChar.ne_one_iff.mp (hψ hi)
    let u := (Pi.single i x : Frequencies K N)
    have hu : phase ψ f u ≠ 1 := by
      simpa [phase,residue,u,Pi.single_apply,AddChar.mulShift_apply,mul_comm] using hx
    refine eq_zero_of_mul_eq_self_left hu ?_
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun g => (phase_add_right _ _ _ _).symm)

def indicatorSum (ψ : AddChar K ℂ) (A : Finset K[X]) (g : Frequencies K N) : ℂ :=
  ∑ f ∈ A, phase ψ f g

/-- The character-weighted Plancherel calculation immediately following (4.1). -/
theorem pair_identity {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {A : Finset K[X]}
    (ha : Bounded N A) {d : K[X]} (hd : d.natDegree ≤ N) :
    ∑ g : Frequencies K N, (phase ψ d g).re * Complex.normSq (indicatorSum ψ A g) =
      ∑ x ∈ A, ∑ y ∈ A, if d+x-y=0 then ((Fintype.card K:ℝ)^(N+1)) else 0 := by
  have hex (g : Frequencies K N) :
      phase ψ d g * (Complex.normSq (indicatorSum ψ A g):ℂ) =
      ∑ x ∈ A, ∑ y ∈ A, phase ψ (d+x-y) g := by
    rw [← Complex.mul_conj,indicatorSum,map_sum]
    simp only [sub_eq_add_neg,phase_add,phase_neg,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  have h : ∑ g : Frequencies K N, phase ψ d g * (Complex.normSq (indicatorSum ψ A g):ℂ) =
      ∑ x ∈ A, ∑ y ∈ A, if d+x-y=0 then ((Fintype.card K:ℂ)^(N+1)) else 0 := by
    simp_rw [hex]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    exact orthogonal hψ (natDegree_sub_le _ _ |>.trans
      (max_le ((natDegree_add_le _ _).trans (max_le hd (ha x hx))) (ha y hy)))
  apply_fun Complex.re at h
  have hz : (((Fintype.card K : ℂ)^(N+1))).re = (Fintype.card K : ℝ)^(N+1) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow,Complex.ofReal_re]
  simpa [Complex.re_sum,apply_ite Complex.re,Complex.mul_re,hz] using h
end
end FunctionFieldSarkozy
