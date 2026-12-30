import Progressions.Lift
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open Finset Polynomial
noncomputable section
namespace Progressions
variable {d k N W M : ℕ} [NeZero N] {P : Family d k}

def Bounded (f : Box d N → ℝ) (ν : Box d N → ℝ) : Prop :=
  ∀ x, 0 ≤ f x ∧ f x ≤ ν x

/-- Count comparison for a single summand of the multilinear telescoping
identity. The other factors may be either of the two endpoint functions. -/
def Mixed (P : Family d k) (W M : ℕ) (f g : Box d N → ℝ) (ε : ℝ) : Prop :=
  ∀ j : Fin k, ∀ F : Fin k → Box d N → ℝ, F j = f - g →
    (∀ i, i ≠ j → F i = f ∨ F i = g) → |multi P W M F| ≤ ε

theorem telescope {f g : Box d N → ℝ} {ε : ℝ} (h : Mixed P W M f g ε) :
    |avg P W M f - avg P W M g| ≤ k * ε := by
  classical
  let t (s : Finset (Fin k)) (i : Fin k) := if i ∈ s then f else g
  have hh (s : Finset (Fin k)) :
      |multi P W M (t s) - avg P W M g| ≤ s.card * ε := by
    induction s using Finset.induction_on with
    | empty => simp [t,avg]
    | @insert j s hj ih =>
      let F (i : Fin k) := if i = j then f - g else t s i
      have he : multi P W M (t (insert j s)) - multi P W M (t s) = multi P W M F := by
        unfold multi mass
        rw [← sub_div,← sum_sub_distrib]
        congr 1
        refine sum_congr rfl fun y _ => ?_
        rw [← sub_div,← sum_sub_distrib]
        congr 1
        refine sum_congr rfl fun x _ => ?_
        let u (i : Fin k) := x + shift P W N y i
        change (∏ i, t (insert j s) i (u i)) - (∏ i, t s i (u i)) = ∏ i, F i (u i)
        have e₁ : (∏ i ∈ univ.erase j, t (insert j s) i (u i)) =
            ∏ i ∈ univ.erase j, t s i (u i) :=
          prod_congr rfl fun i hi => by simp [t,(mem_erase.mp hi).1]
        have e₂ : (∏ i ∈ univ.erase j, F i (u i)) =
            ∏ i ∈ univ.erase j, t s i (u i) :=
          prod_congr rfl fun i hi => by simp [F,(mem_erase.mp hi).1]
        rw [← mul_prod_erase _ (fun i => t (insert j s) i (u i)) (mem_univ j),
          ← mul_prod_erase _ (fun i => t s i (u i)) (mem_univ j),
          ← mul_prod_erase _ (fun i => F i (u i)) (mem_univ j),e₁,e₂]
        simp [F,t,hj,sub_mul]
      have hF := h j F (by simp [F]) (by
        intro i hi
        by_cases hs : i ∈ s <;> simp [F,t,hi,hs])
      rw [← he] at hF
      apply (abs_sub_le _ (multi P W M (t s)) _).trans
      rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
      linarith
  simpa [t,avg] using hh univ

def Dense (P : Family d k) (W M N : ℕ) [NeZero N] (δ c : ℝ) : Prop :=
  ∀ g : Box d N → ℝ, Bounded g (fun _ => 1) → δ ≤ mass g → c ≤ avg P W M g

theorem halve (g : Box d N → ℝ) :
    mass (fun x => g x / 2) = mass g / 2 ∧
    avg P W M (fun x => g x / 2) = avg P W M g / 2^k := by
  constructor
  · unfold mass
    simp only [div_eq_mul_inv,← sum_mul]
    ring
  · unfold avg multi mass
    simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
    simp only [div_eq_mul_inv,← sum_mul]
    ring
    
/-- Dense comparison plus recurrence. Keeping the cap at two covers both
Corollary 4.2 of the lattice paper and the unit cap in the twin paper. -/
theorem positive_of_model {f g : Box d N → ℝ} {δ c : ℝ} (hc : 0 < c)
    (hd : Dense P W M N (δ/4) c) (hf : δ ≤ mass f)
    (hg : Bounded g (fun _ => 2)) (hm : |mass f - mass g| ≤ δ/2)
    (hΛ : |avg P W M f - avg P W M g| ≤ c/2) :
    0 < avg P W M f := by
  obtain ⟨hm',ha⟩ := halve (P:=P) (W:=W) (M:=M) g
  have hr := hd (fun x => g x / 2) (by
    intro x
    have hh := hg x
    constructor <;> linarith [hh.1,hh.2]) (by rw [hm']; linarith [(abs_le.mp hm).2])
  rw [ha, le_div_iff₀ (by positivity : (0:ℝ)<2^k)] at hr
  have hx : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have he := le_mul_of_one_le_right hc.le hx
  linarith [(abs_le.mp hΛ).1]

end Progressions
