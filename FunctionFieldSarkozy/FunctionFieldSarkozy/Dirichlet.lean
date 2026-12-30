import FunctionFieldSarkozy.Analytic

/-! Dirichlet approximation, Lemma 3.6, in additive character coordinates.
A rational frequency is represented by a character factoring through a
polynomial modulus. An error of order below −(B + deg r) annihilates every
polynomial of degree below B + deg r. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N B : ℕ}

def pairing (B : ℕ) (χ : AddChar K[X] ℂ) (r : K[X]) : AddChar (degreeLT K B) ℂ where
  toFun f := χ (r*f.val)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by intros; simp [mul_add,AddChar.map_add_eq_mul]

set_option maxHeartbeats 1200000 in
theorem dirichlet_denominator (B : ℕ) (χ : AddChar K[X] ℂ) :
    ∃ r : K[X], r ≠ 0 ∧ r.natDegree ≤ B ∧
      ∀ f : K[X], f.natDegree < B → χ (r*f) = 1 := by
  let e := (degreeLTEquiv K B).toEquiv
  let : Fintype (degreeLT K B) := Fintype.ofEquiv _ e.symm
  let g : box K B → AddChar (degreeLT K B) ℂ := fun x => pairing B χ x.val
  have h : Fintype.card (AddChar (degreeLT K B) ℂ) < Fintype.card (box K B) := by
    rw [AddChar.card_eq,Fintype.card_congr e,Fintype.card_coe,card_box]
    simp only [Fintype.card_fun,Fintype.card_fin]
    exact pow_lt_pow_right₀ Fintype.one_lt_card (Nat.lt_succ_self B)
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g h
  refine ⟨a.val-b.val, sub_ne_zero.mpr (fun h => hne (Subtype.ext h)),
    (natDegree_sub_le _ _).trans (max_le (mem_box.mp a.property) (mem_box.mp b.property)),?_⟩
  intro f hf
  have hd : f ∈ degreeLT K B := mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hf))
  have hh : χ (a.val*f) = χ (b.val*f) := DFunLike.congr_fun he ⟨f,hd⟩
  rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,hh,← AddChar.map_add_eq_mul,
    add_neg_cancel,AddChar.map_zero_eq_one]

def negativeRemainder (χ : AddChar K[X] ℂ) (r : K[X]) : AddChar K[X] ℂ where
  toFun f := χ (-(f%r))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by intros; rw [Polynomial.add_mod,neg_add,AddChar.map_add_eq_mul]

omit [Fintype K] in
theorem quotient_degree {f r : K[X]} (hr : r ≠ 0) (hB : 0 < B)
    (hf : f.natDegree < B + r.natDegree) : (f/r).natDegree < B := by
  by_cases he : f/r = 0
  · rwa [he,natDegree_zero]
  have hmod : (f%r).natDegree ≤ r.natDegree := natDegree_le_of_degree_le
    ((degree_mod_lt f hr).le.trans degree_le_natDegree)
  have hh : r*(f/r) = f - f%r := by rw [EuclideanDomain.mod_eq_sub_mul_div]; abel
  have hq : r.natDegree + (f/r).natDegree ≤ max f.natDegree r.natDegree := by
    rw [← natDegree_mul hr he,hh]
    exact (natDegree_sub_le _ _).trans (max_le_max le_rfl hmod)
  omega

theorem lemma_3_6 (hB : 0 < B) (χ : AddChar K[X] ℂ) :
    ∃ ρ : AddChar K[X] ℂ, ∃ r : K[X], r ≠ 0 ∧ r.natDegree ≤ B ∧
      (∀ f, ρ (r*f) = 1) ∧
      ∀ f : K[X], f.natDegree < B + r.natDegree → (ρ*χ) f = 1 := by
  obtain ⟨r,hr,hd,hs⟩ := dirichlet_denominator B χ
  refine ⟨negativeRemainder χ r,r,hr,hd,?_,?_⟩
  · intro f
    change χ (-((r*f)%r)) = 1
    rw [EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right r f),neg_zero,AddChar.map_zero_eq_one]
  intro f hf
  change χ (-(f%r)) * χ f = 1
  rw [← AddChar.map_add_eq_mul,EuclideanDomain.mod_eq_sub_mul_div,
    show -(f-r*(f/r))+f = r*(f/r) by abel]
  exact hs _ (quotient_degree hr hB hf)

end
end FunctionFieldSarkozy.Paper
