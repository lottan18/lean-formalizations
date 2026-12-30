import SchurLike.Main
import SchurLike.RefinedExpansion

/-! The unnumbered product estimate at the end of the proof of Theorem 1
in Hegde, Lott, Petridis and Ponagandla, arXiv:2608.03661v1.

The remark gives no details of the improved bookkeeping. We keep the
weighted induction and Lemmas 2 and 3. Starting the order at the chosen
vertex avoids the first split. The small-degree weights follow from
the triangle argument inside the induction. -/
noncomputable section
open Finset
open scoped Classical
namespace SchurLike.Refined
variable {r N m : ℕ} (φ : ℕ → Fin r) {H : Finset ℕ} {v : ℕ}

theorem local_bound (hH : H ⊆ Icc 1 (N+1)) (hv : v ∈ H) (hm : 1 ≤ m)
    (hf : ¬ Solution φ N m) (h : Minimal φ m H) (c : Fin r)
    (hd : ∀ x ∈ H, degree φ H v ≤ degree φ H x) (hd' : 1 ≤ degree φ H v) :
    w m (degree φ H v) + (degree φ H v:ℝ) * total φ m H (neighbors φ H c {v}) ≤ 1 := by
  let d := degree φ H v
  let Y := total φ m H (neighbors φ H c {v})
  change w m d + (d:ℝ) * Y ≤ 1
  by_cases hg : 3 ≤ d
  · have hw := cost_bound m hd'
    have ht := neighborhood_bound φ hH hv hm hf h c hd hg
    apply le_of_mul_le_mul_left _ (cost_pos m d)
    have he := cost_eq m hg
    change cost m d * w m d ≤ 1 at hw
    change (d:ℝ) * (cost m d * Y) ≤ 2 * root m d at ht
    linarith only [hw,ht,he]
  · have ht : cost m d * Y ≤ 1 := triangle_bound φ hH hv hm hf h c hd
    change 1 ≤ d at hd'
    interval_cases d <;> norm_num [cost,w] at ht ⊢ <;> linarith

theorem weighted (hm : 1 ≤ m) (hf : ¬ Solution φ N m)
    (H : Finset ℕ) (hH : H ⊆ Icc 1 (N+1)) : total φ m H H ≤ 1 := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases hcard : 1 < H.card
    case neg =>
      calc
        total φ m H H ≤ ∑ _ ∈ H, (1:ℝ) := by
          apply sum_le_sum
          intro x _
          simpa only [w,product_zero,inv_one] using
            w_anti m (Nat.zero_le (degree φ H x))
        _ ≤ 1 := by simpa using (show (H.card:ℝ) ≤ 1 by exact_mod_cast le_of_not_gt hcard)
    by_contra! h
    have hmin : Minimal φ m H := ⟨h,fun K hK => ih K hK (hK.1.trans hH)⟩
    obtain ⟨v,hv,hd⟩ := exists_min_image H (degree φ H) (card_pos.mp (by omega))
    have hd' := degree_pos φ hcard v
    let B := fun c => total φ m H (neighbors φ H c {v})
    obtain ⟨c,_,hc⟩ := exists_max_image (colors φ H v) B (card_pos.mp hd')
    have hb := (first_sum φ m hv).trans (sum_le_sum (fun a ha => hc a ha))
    rw [sum_const,nsmul_eq_mul] at hb
    have hl := local_bound φ hH hv hm hf hmin c hd hd'
    change total φ m H H - w m (degree φ H v) ≤
      (degree φ H v:ℝ) * total φ m H (neighbors φ H c {v}) at hb
    linarith

theorem count (hm : 1 ≤ m) (hf : ¬ Solution φ N m) : (N:ℝ) + 1 ≤ product m r := by
  let G := Icc 1 (N+1)
  have hG : G.card = N+1 := by simp [G]
  have hw : (∑ _ ∈ G, w m r) ≤ total φ m G G := by
    apply sum_le_sum
    intro x _
    exact w_anti m (by simpa [degree] using card_le_univ (colors φ G x))
  have hb := hw.trans (weighted φ hm hf G (Subset.refl _))
  rw [sum_const,nsmul_eq_mul,hG,Nat.cast_add,Nat.cast_one,w] at hb
  simpa only [one_mul] using (mul_inv_le_iff₀ (product_pos m r)).mp hb

theorem S_le_product (hm : 1 ≤ m) (r : ℕ) : (S m r : ℝ) ≤ product m r := by
  by_cases hs : S m r = 0
  · simpa only [hs,Nat.cast_zero] using (product_pos m r).le
  have hf : ¬ Forces m r (S m r - 1) := fun h => by have := S_le h; omega
  unfold Forces at hf
  push Not at hf
  obtain ⟨φ,hφ⟩ := hf
  have h := count φ hm hφ
  rwa [Nat.cast_sub (by omega : 1 ≤ S m r),Nat.cast_one,sub_add_cancel] at h

theorem factor_eq (m : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    cost m k = 1 + (2:ℝ)^(1-(m:ℝ)⁻¹) * (k:ℝ)^((m:ℝ)⁻¹) := by
  rw [cost_eq m hk,root,Real.div_rpow (by positivity) (by positivity),
    Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
  ring

theorem product_eq (m : ℕ) (hr : 2 ≤ r) :
    product m r = 5 * ∏ k ∈ Icc 3 r, (1 + (2:ℝ)^(1-(m:ℝ)⁻¹) * (k:ℝ)^((m:ℝ)⁻¹)) := by
  induction r,hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [product_succ,ih,prod_Icc_succ_top (by omega),factor_eq m (by omega : 3 ≤ r+1),mul_assoc]

end SchurLike.Refined

namespace SchurLike

/-- Final remark, page 5. The empty product also covers one color. -/
theorem sharper_product {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (S m r : ℝ) ≤ 5 * ∏ k ∈ Icc 3 r, (1 + (2:ℝ)^(1-(m:ℝ)⁻¹) * (k:ℝ)^((m:ℝ)⁻¹)) := by
  apply (Refined.S_le_product hm r).trans
  rcases eq_or_lt_of_le hr with rfl|h
  · norm_num
  exact (Refined.product_eq m h).le

end SchurLike
