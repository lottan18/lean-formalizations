import FunctionFieldSarkozy.TailSymmetry

/-! The weighted divisor sum of §9 at the cutoff needed for Proposition 5.4. -/
namespace FunctionFieldSarkozy.Paper.Tail
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section

theorem geometric {t : ℝ} (ht : 0 < t) (ht' : t < 1) {M : ℕ} (S : Finset ℕ)
    (hs : ∀ m ∈ S, M ≤ m) :
    ∑ m ∈ S, t^m ≤ t^M * (1-t)⁻¹ := by
  let T := S.image (fun m => m-M)
  have h : ∑ m ∈ S, t^m = t^M * ∑ k ∈ T, t^k := by
    unfold T
    rw [sum_image,mul_sum]
    · refine sum_congr rfl (fun i hi => ?_)
      rw [← pow_add,Nat.add_sub_of_le (hs i hi)]
    · intro i hi j hj he
      have hi' := hs i hi
      have hj' := hs j hj
      change i-M = j-M at he
      omega
  rw [h,← tsum_geometric_of_lt_one ht.le ht']
  exact mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one ht.le ht').sum_le_tsum T (fun i _ => by positivity))
    (by positivity)

theorem lemma_9_2 (K : Type*) [Field K] [Fintype K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : K[X]) (S : Finset (Three K)), Good (N/12) r →
      (∀ p ∈ S, valid r p ∧ N/12 < highest p) →
      ∑ p ∈ S, mass r p ≤
        (Fintype.card K:ℝ)^((N:ℝ)*ε) / (Fintype.card K:ℝ)^((N:ℝ)/12) := by
  let q := (Fintype.card K:ℝ)
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0 < q := by linarith
  let δ := min ε (1/2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ' : δ-1 < 0 := by
    have : δ ≤ 1/2 := min_le_right _ _
    linarith
  let t := q^(δ-1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := by
    unfold t
    exact (rpow_lt_rpow_of_exponent_lt hq hδ').trans_eq (rpow_zero _)
  have h1 : 0 < (1-t)⁻¹ := inv_pos.mpr (by linarith)
  obtain ⟨m₀,hm⟩ := eventually_atTop.1 (shell_bound K hδ)
  filter_upwards [eventually_ge_atTop (12*m₀+1),
    absorb (1-t)⁻¹ 0 hq (half_pos hε) h1] with N hn ha
  intro r S hr hs
  let T := S.image highest
  have hT (m) (h : m ∈ T) : N/12+1 ≤ m := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (hs p hp).2
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rw [mul_zero,rpow_zero,mul_one,zero_add] at ha
  have hb : (1-t)⁻¹ ≤ q^((N:ℝ)*(ε/2)) := (le_mul_of_one_le_right h1.le hN).trans ha
  have htN : t^(N/12+1) ≤ q^((δ-1)*((N:ℝ)/12)) := by
    unfold t
    rw [← rpow_mul_natCast hp.le]
    apply rpow_le_rpow_of_exponent_le hq.le
    apply mul_le_mul_of_nonpos_left _ hδ'.le
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show N ≤ (N/12+1)*12 by omega)
  have he (p) (h : p ∈ S) : highest p ∈ T := mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to he]
  calc
    _ ≤ ∑ m ∈ T, t^m := by
      apply sum_le_sum
      intro m h
      have hh := hT m h
      have hd := hr.2.2
      unfold t
      rw [← rpow_mul_natCast hp.le,mul_comm]
      exact hm m (by omega) r _ ⟨hr.1,hr.2.1,by omega⟩
        (fun p hp => ⟨(hs p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
    _ ≤ t^(N/12+1) * (1-t)⁻¹ := geometric ht ht' _ hT
    _ ≤ q^((δ-1)*((N:ℝ)/12)) * q^((N:ℝ)*(ε/2)) := mul_le_mul htN hb h1.le (by positivity)
    _ ≤ q^((N:ℝ)*ε)/q^((N:ℝ)/12) := by
      rw [← rpow_add hp,← rpow_sub hp]
      apply rpow_le_rpow_of_exponent_le hq.le
      nlinarith [mul_le_mul_of_nonneg_left (show δ ≤ ε from min_le_left _ _) (Nat.cast_nonneg N)]

end
end FunctionFieldSarkozy.Paper.Tail
