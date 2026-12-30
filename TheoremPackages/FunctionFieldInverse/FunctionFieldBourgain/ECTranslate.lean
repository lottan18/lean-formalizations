import FunctionFieldBourgain.ECMixed

/-! # The alternate system, Kuo–Liu–Zhao Lemma 4.2
It suffices to retain the closure property used in the translation step. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset LLWProof
open scoped Classical
variable {I ι F : Type*} [Fintype I] [Fintype ι] [Field F] {p : ℕ}
    [Fact p.Prime] {d : I → ℕ}

/-- Each positive lower shadow exponent belongs to the Frobenius closure.
An upper bound on the exponent is inherited from the original index. -/
def extendedClosed (p : ℕ) (d : I → ℕ) :=
  ∀ i j, 0 < j → Below p j (d i) → ∃ k ν, j = p^ν*d k

theorem independent_closed (p : ℕ) [Fact p.Prime] (r : ι → ℕ) :
    extendedClosed p (fun i : ↥(independent p r) => i.val) := by
  intro i j hj hb
  obtain ⟨a,ha,he⟩ := mem_image.mp i.property
  let n := a.factorization p
  have ha' : p^n * i.val = a := by rw [← he]; exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have ht : Below p (p^n*j) a := by
    rw [← ha']
    have hm := Choose.choose_pow_mul_pow_mul_modEq_choose_nat
      (p:=p) (k:=n) (a:=i.val) (b:=j)
    exact fun h => hb ((hm.dvd_iff dvd_rfl).mp h)
  obtain ⟨_,u,hu⟩ := mem_shadow.mp ha
  have hn := (Fact.out : p.Prime).pos
  have hm : p^n*j ∈ shadow p r := mem_shadow.mpr ⟨by positivity,u,ht.trans hu⟩
  obtain ⟨ν,b,hd,hj'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj.ne' p (Fact.out : p.Prime).ne_one
  refine ⟨⟨b,mem_image.mpr ⟨_,hm,?_⟩⟩,ν,hj'⟩
  rw [hj',← mul_assoc,← pow_add,strip_pow hd]

variable [CharP F p]

def signs (F : Type*) [Field F] (σ : I → ℤ) (i : I) : F[X] := σ i

theorem signed_frob (p : ℕ) [Fact p.Prime] [CharP F p]
    (σ : I → ℤ) (x : I → F[X]) (ν k : ℕ) :
    signedSum (signs F σ) x (p^ν*k) = signedSum (signs F σ) x k ^ (p^ν) := by
  rw [← iterateFrobenius_def,signedSum,signedSum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,signs,map_intCast,iterateFrobenius_def,← pow_mul,mul_comm k]

omit [Fact p.Prime] [CharP F p] in
theorem signed_translate (σ x : I → F[X]) (c : F[X]) (k : ℕ) :
    signedSum σ (fun i => x i + c) k =
      ∑ j ∈ range (k+1), signedSum σ x j * c^(k-j) * (k.choose j:F[X]) := by
  simp only [signedSum,add_pow,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem translate (hc : extendedClosed p d) (σ : I → ℤ) (x y : I → F[X]) (u c : F[X])
    (h : ∀ i, u ∣ signedSum (signs F σ) x (d i) - signedSum (signs F σ) y (d i)) :
    ∀ i, u ∣ signedSum (signs F σ) (fun j => x j + c) (d i) -
      signedSum (signs F σ) (fun j => y j + c) (d i) := by
  intro i
  rw [signed_translate,signed_translate,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  rw [← sub_mul,← sub_mul]
  by_cases hj : j = 0
  · simp [hj,signedSum]
  by_cases hb : Below p j (d i)
  · obtain ⟨k,ν,rfl⟩ := hc i j (Nat.pos_of_ne_zero hj) hb
    rw [signed_frob p,signed_frob p]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((h k).trans (sub_dvd_pow_sub_pow _ _ _)) _) _
  · rw [(CharP.cast_eq_zero_iff F[X] p _).mpr (not_not.mp hb),mul_zero]
    exact dvd_zero _

end FunctionFieldBourgain.EC
