import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic

/-! # The greedy lower bound following Theorem 1.1
Only positive bases are allowed, and powers may be repeated. -/
noncomputable section
namespace OddPowers
open Finset
variable {N k s : ℕ}

/-- A positive sum in A−A has the form x−y, equivalently x=y+sum. -/
def Avoids (k s : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ a : Fin s → ℕ, (∀ j, 0 < a j) → x ≠ y + ∑ j, a j^k

def sums (k s N : ℕ) : Finset ℕ :=
  (Fintype.piFinset (fun _ : Fin s => Icc 1 ⌊(N:ℝ)^(k:ℝ)⁻¹⌋₊)).image
    fun a => ∑ j, a j^k

theorem sum_mem (hk : 0 < k) {a : Fin s → ℕ} (ha : ∀ j, 0 < a j)
    (h : ∑ j, a j^k ≤ N) : ∑ j, a j^k ∈ sums k s N := by
  refine mem_image.mpr ⟨a,Fintype.mem_piFinset.mpr (fun j => mem_Icc.mpr ⟨ha j,?_⟩),rfl⟩
  apply Nat.le_floor
  apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
  rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  exact_mod_cast (single_le_sum (f:=fun i => a i^k)
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans h

theorem sums_card (k s N : ℕ) : ((sums k s N).card:ℝ) ≤ (N:ℝ)^((s:ℝ)/k) := by
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [Fintype.card_piFinset_const,Nat.card_Icc,Nat.add_sub_cancel,
    Nat.cast_pow,div_eq_inv_mul,Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _

/-- Take the least remaining element x, deleting x and x+D. -/
theorem greedy (D S : Finset ℕ) :
    ∃ A ⊆ S, S.card ≤ A.card * (D.card+1) ∧
      ∀ x ∈ A, ∀ y ∈ A, y < x → x-y ∉ D := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨∅,Subset.rfl,by simp,by simp⟩
    let u := S.min' hs
    have hu : u ∈ S := S.min'_mem hs
    let E := insert u (D.image (fun z => u+z))
    have he : u ∈ E := mem_insert_self _ _
    have hlt : S \ E ⊂ S :=
      ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hu)).2 he⟩
    obtain ⟨A,hA,hcard,havoid⟩ := ih _ hlt
    have hu' : u ∉ A := fun h => (mem_sdiff.mp (hA h)).2 he
    have hmin {x} (hx : x ∈ A) : u ≤ x := S.min'_le x (mem_sdiff.mp (hA hx)).1
    refine ⟨insert u A,insert_subset hu (hA.trans sdiff_subset),?_,?_⟩
    · have hc : E.card ≤ D.card+1 := (card_insert_le _ _).trans
        (Nat.add_le_add_right card_image_le _)
      rw [card_insert_of_notMem hu',Nat.add_mul,one_mul]
      exact card_le_card_sdiff_add_card.trans (Nat.add_le_add hcard hc)
    · intro x hx y hy hyx
      rcases mem_insert.mp hx with rfl|hx
      · rcases mem_insert.mp hy with rfl|hy
        · exact (lt_irrefl _ hyx).elim
        · exact (hyx.not_ge (hmin hy)).elim
      rcases mem_insert.mp hy with rfl|hy
      · intro hd
        exact (mem_sdiff.mp (hA hx)).2 (mem_insert_of_mem (mem_image.mpr
          ⟨_,hd,Nat.add_sub_of_le hyx.le⟩))
      exact havoid x hx y hy hyx

/-- The paper's lower bound with the explicit constant 1/2. -/
theorem greedy_lower (hk : 0 < k) (hs : 0 < s) (hN : 0 < N) :
    ∃ A ⊆ Icc 1 N, Avoids k s A ∧ (N:ℝ)^(1-(s:ℝ)/k)/2 ≤ A.card := by
  obtain ⟨A,hA,hcard,havoid⟩ := greedy (sums k s N) (Icc 1 N)
  refine ⟨A,hA,?_,?_⟩
  · intro x hx y hy a ha he
    have hp : 0 < ∑ j, a j^k :=
      sum_pos (fun j _ => pow_pos (ha j) k) ⟨⟨0,hs⟩,mem_univ _⟩
    have hn := (mem_Icc.mp (hA hx)).2
    apply havoid x hx y hy (by omega)
    rw [he,Nat.add_sub_cancel_left]
    exact sum_mem hk ha (by omega)
  · rw [Nat.card_Icc,Nat.add_sub_cancel] at hcard
    have h₁ : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hr : (1:ℝ) ≤ (N:ℝ)^((s:ℝ)/k) := Real.one_le_rpow h₁ (by positivity)
    have hb : (N:ℝ) ≤ A.card*((sums k s N).card+(1:ℝ)) := by exact_mod_cast hcard
    have hn := hb.trans (mul_le_mul_of_nonneg_left (add_le_add (sums_card k s N) hr)
      (Nat.cast_nonneg _))
    rw [Real.rpow_sub (by positivity),Real.rpow_one,div_le_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
    linarith

end OddPowers
