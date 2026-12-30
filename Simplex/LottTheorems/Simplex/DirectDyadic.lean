import LottTheorems.Simplex.DirectGram
import LottTheorems.Simplex.MatrixDyadic

/-! Accumulating the one-column estimates. After weighting by the cost of
the next extension, each interior height contributes exactly its square. -/
namespace LottTheorems.Simplex
open Finset SimplexDensity.LatticeGeometry Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000

theorem direct_dyadic {I : Type*} [Fintype I] (p : ℕ) (f : I → ℝ)
    {C D : ℝ} (hc : 0 ≤ C) (hd : 1 ≤ D)
    (hf : ∀ i, 1 ≤ f i) (hu : ∀ i, f i ≤ D)
    (hcut : ∀ x : ℝ, 1 ≤ x → (Fintype.card {i // f i ≤ x}:ℝ) ≤ C*x^(p+2)) :
    (∑ i, (f i ^ p)⁻¹) ≤ C*2^(p+3)*D^2 := by
  obtain ⟨J,hlo,hhi⟩ := exists_nat_pow_near hd (by norm_num : (1:ℝ)<2)
  let A j := univ.filter (fun i => (2:ℝ)^j ≤ f i ∧ f i ≤ 2^(j+1))
  have hA (i) : ∃ j ∈ range (J+1), i ∈ A j := by
    obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (hf i) (by norm_num : (1:ℝ)<2)
    have hkJ : k < J+1 := by
      by_contra! he
      exact not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) he).trans
        (hk.trans (hu i))) hhi
    exact ⟨k,mem_range.mpr hkJ,mem_filter.mpr ⟨mem_univ _,hk,hk'.le⟩⟩
  have hsum (j : ℕ) :
      (∑ i ∈ A j, (f i ^ p)⁻¹) ≤ C*2^(p+2)*2^(j*2) := by
    have hcard : ((A j).card:ℝ) ≤ C*((2:ℝ)^(j+1))^(p+2) := by
      refine le_trans ?_ (hcut _ (one_le_pow₀ (by norm_num)))
      rw [Nat.cast_le,← Fintype.card_coe]
      apply Fintype.card_le_of_injective (fun i : ↥(A j) =>
        (⟨i.val,(mem_filter.mp i.property).2.2⟩ : {i // f i ≤ (2:ℝ)^(j+1)}))
      exact fun _ _ h => Subtype.ext (Subtype.mk.inj h)
    calc
      _ ≤ ∑ _i ∈ A j, (((2:ℝ)^j)^p)⁻¹ := sum_le_sum fun i hi =>
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2.1 _)
      _ = ((A j).card:ℝ)*(((2:ℝ)^j)^p)⁻¹ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ C*((2:ℝ)^(j+1))^(p+2)*(((2:ℝ)^j)^p)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [pow_succ (2:ℝ) j,mul_pow,pow_add ((2:ℝ)^j),pow_mul]; field_simp
  calc
    _ ≤ ∑ i, ∑ j ∈ range (J+1), if i ∈ A j then (f i ^ p)⁻¹ else 0 := by
      apply sum_le_sum
      intro i _
      have := zero_le_one.trans (hf i)
      obtain ⟨j,hj,hi⟩ := hA i
      refine le_trans ?_ (single_le_sum (f:=fun k => if i ∈ A k then (f i ^ p)⁻¹ else 0)
        (fun k _ => by split <;> positivity) hj)
      rw [if_pos hi]
    _ = ∑ j ∈ range (J+1), ∑ i ∈ A j, (f i ^ p)⁻¹ := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    _ ≤ ∑ j ∈ range (J+1), C*2^(p+2)*2^(j*2) := sum_le_sum fun j _ => hsum j
    _ ≤ C*2^(p+2)*(2*2^(J*2)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (dyadic_series_le 2 J (by decide)) (by positivity)
    _ = C*2^(p+3)*((2:ℝ)^J)^2 := by rw [pow_mul,show p+3=p+2+1 by omega,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo _) (by positivity)

def directChainCost (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => directChainCost n j * 2^(n-j-1+3) * directCost n j

theorem directChainCost_pos (n j : ℕ) : 0 < directChainCost n j := by
  induction j with
  | zero => simp [directChainCost]
  | succ j ih => exact mul_pos (mul_pos ih (by positivity)) (directCost_pos _ _)

/-- A chain is encoded by its actual integral sublattices, not by their bases. -/
def DirectPrefix {n : ℕ} (j : ℕ) (F : ℕ → DirectLattice n) : Fin (j+1) → DirectLattice n :=
  fun i => F i.val

def DirectAdmissible {n : ℕ} (j : ℕ) (F : ℕ → DirectLattice n) : Prop :=
  F 0 = ⊥ ∧ (∀ k ≤ j, finrank ℤ (F k) = k) ∧
    (∀ k < j, DirectStep (F k) (F (k+1)) ∧ latticeDet (F k) ≤ latticeDet (F (k+1)))

theorem direct_step_cost {n j : ℕ} (hj : j < n) (L : DirectLattice n)
    (hr : finrank ℤ L = j) {I : Type*} [Fintype I] (U : I → DirectLattice n)
    (hi : Function.Injective U)
    (hs : ∀ i, DirectStep L (U i) ∧ latticeDet L ≤ latticeDet (U i))
    {D : ℝ} (hd : 1 ≤ D) (hu : ∀ i, latticeDet (U i) ≤ D) :
    (Fintype.card I:ℝ) ≤ directCost n j * D^(n-j) * (latticeDet L ^ (n-j-1))⁻¹ := by
  have hd' : 0 < D := zero_lt_one.trans_le hd
  have ht := directCost_pos n j
  have hp := latticeDet_pos L
  cases isEmpty_or_nonempty I with
  | inl he => simp only [Fintype.card_eq_zero, Nat.cast_zero]; positivity
  | inr he =>
    obtain ⟨i⟩ := he
    refine (direct_step_count L hr U hi (fun i => (hs i).1) ((hs i).2.trans (hu i)) hu).trans_eq ?_
    rw [div_pow]
    rw [show latticeDet L ^ (n-j) = latticeDet L ^ (n-j-1) * latticeDet L by
      rw [← pow_succ,show n-j-1+1=n-j by omega]]
    field_simp

end
end LottTheorems.Simplex
