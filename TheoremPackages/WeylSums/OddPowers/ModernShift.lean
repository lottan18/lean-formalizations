import OddPowers.ModernCompletion
import OddPowers.VMVTDefs

/-! Translating each variable by the same h expresses the s-th
power of the Weyl sum using tuples on [1,2P]. For a fixed tuple,
the admissible translations form an interval. -/

noncomputable section
open Finset Real CircleMethod
namespace OddPowers.Modern
open VMVT
variable {P q d k s : ℕ} {a : ℤ} {α : ℝ}

def ok (P : ℕ) (x : Fin s → ℕ) (h : ℕ) : Prop := ∀ i, h+1 ≤ x i ∧ x i ≤ h+P

open scoped Classical in
def window (P : ℕ) (x : Fin s → ℕ) := (Icc 1 P).filter (ok P x)

theorem window_interval (P : ℕ) (x : Fin s → ℕ) :
    ∃ l u : ℕ, 1 ≤ l ∧ u ≤ P ∧ window P x = Icc l u := by
  classical
  by_cases h : (window P x).Nonempty
  · let l := (window P x).min' h
    let u := (window P x).max' h
    have hl : l ∈ window P x := min'_mem _ _
    have hu : u ∈ window P x := max'_mem _ _
    obtain ⟨hl',hL⟩ := mem_filter.mp hl
    obtain ⟨hu',hU⟩ := mem_filter.mp hu
    refine ⟨l,u,(mem_Icc.mp hl').1,(mem_Icc.mp hu').2,?_⟩
    ext n
    constructor
    · exact fun hn => mem_Icc.mpr ⟨min'_le _ _ hn,le_max' _ _ hn⟩
    intro hn
    obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hl').1.trans hn,
      hn'.trans (mem_Icc.mp hu').2⟩,fun i => ?_⟩
    have := hU i
    have := hL i
    omega
  exact ⟨1,0,le_rfl,Nat.zero_le _,by simp [not_nonempty_iff_eq_empty.mp h]⟩

def shifted (k : ℕ) (α : ℝ) (x : Fin s → ℕ) (h : ℕ) : ℂ :=
  stdExp (α * ∑ i, ((x i:ℝ)-h)^k)

theorem exp_sum {ι : Type} (A : Finset ι) (f : ι → ℝ) :
    stdExp (∑ i ∈ A, f i) = ∏ i ∈ A, stdExp (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i B h ih => rw [sum_insert h,prod_insert h,stdExp_add,ih]

theorem tuple_mem (x : Fin s → ℕ) : x ∈ tuples s P ↔ ∀ i, 1 ≤ x i ∧ x i ≤ P := by
  simp [tuples,Fintype.mem_piFinset]

open scoped Classical in
theorem translated (s k : ℕ) (α : ℝ) {h : ℕ} (hh : h ∈ Icc 1 P) :
    (∑ n ∈ Icc 1 P, term k α n)^s =
      ∑ x ∈ tuples s (2*P) with ok P x h, shifted k α x h := by
  rw [mem_Icc] at hh
  have hp : (∑ n ∈ Icc 1 P, term k α n)^s =
      ∑ x ∈ tuples s P, ∏ i, term k α (x i) := by
    unfold tuples
    rw [sum_prod_piFinset (g:=fun (_ : Fin s) n => term k α n)]
    simp
  rw [hp]
  apply sum_bij (fun (x : Fin s → ℕ) _ i => x i+h)
  · intro x hx
    rw [mem_filter,tuple_mem]
    constructor <;> intro i <;> have := (tuple_mem x).mp hx i <;> (try dsimp) <;> omega
  · intro x _ y _ e
    exact funext fun i => Nat.add_right_cancel (congrFun e i)
  · intro y hy
    have hl := (mem_filter.mp hy).2
    refine ⟨fun i => y i - h,(tuple_mem _).mpr ?_,?_⟩
    · intro i
      have := hl i
      omega
    funext i
    change y i - h + h = y i
    have := hl i
    omega
  intro x _
  simp only [shifted,mul_sum,exp_sum,term,Nat.cast_add,add_sub_cancel_right]

theorem average (s k P : ℕ) (α : ℝ) :
    P * ‖∑ n ∈ Icc 1 P, term k α n‖^s ≤
    ∑ x ∈ tuples s (2*P), ‖∑ h ∈ window P x, shifted k α x h‖ := by
  classical
  have he : (P:ℂ) * (∑ n ∈ Icc 1 P, term k α n)^s =
      ∑ x ∈ tuples s (2*P), ∑ h ∈ window P x, shifted k α x h := by
    simp only [window,sum_filter]
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ Icc 1 P, (∑ n ∈ Icc 1 P, term k α n)^s := by simp [Nat.card_Icc]
      _ = _ := sum_congr rfl fun h hh => by rw [translated s k α hh,sum_filter]
  rw [← norm_pow,← Complex.norm_natCast P,← norm_mul,he]
  exact norm_sum_le _ _

end OddPowers.Modern
end
