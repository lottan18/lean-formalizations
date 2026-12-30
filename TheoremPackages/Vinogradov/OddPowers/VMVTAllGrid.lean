import OddPowers.VMVTCount
import OddPowers.VMVTHolderBasic

/-! Extension of the grid computation to every moment. The
orthogonality calculation no longer prescribes the relation
between s and d, which is used only at the critical index. -/
noncomputable section
open Finset Real
namespace OddPowers.VMVT
namespace AllMoments
open Grid

variable {d s M p H X : ℕ}

variable [NeZero M]

def gridMean (d M s X : ℕ) [NeZero M] :=
  ∑ x, weight d M x * ‖signal (wave d M) (Icc 1 X) x‖ ^ (2*s)

lemma spectrum_general (s X : ℕ) (x : Ω d M) :
    (∑ uv ∈ tuples s X ×ˢ tuples s X, packet uv.1 x * star (packet uv.2 x)) =
      ((‖signal (wave d M) (Icc 1 X) x‖ ^ (2*s) : ℝ) : ℂ) := by
  rw [sum_product]
  simp only [←mul_sum,←sum_mul,←star_sum,Grid.spectrum]
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,mul_comm 2 s,pow_mul]

lemma spectrum_total_general :
    (∑ uv ∈ tuples s X ×ˢ tuples s X, (corr d M uv.1 uv.2).re) =
      ∑ x : Ω d M, ‖signal (wave d M) (Icc 1 X) x‖ ^ (2*s) := by
  rw [←Complex.re_sum]
  unfold corr
  rw [sum_comm]
  simp only [spectrum_general,Complex.re_sum,Complex.ofReal_re]

lemma count_le (d M s X : ℕ) [NeZero M] : (VMVT.count d s X:ℝ) ≤ gridMean d M s X := by
  classical
  let T := tuples s X
  let V := (T ×ˢ T).filter (fun p : (Fin s → ℕ) × (Fin s → ℕ) =>
    ∀ j ∈ Icc 1 d, moment p.1 j = moment p.2 j)
  have he : VMVT.count d s X = V.card := by unfold V T VMVT.count; congr 2
  have hc : 0 < (Fintype.card (Ω d M):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold gridMean weight
  rw [he,←mul_sum,le_inv_mul_iff₀ hc,←spectrum_total_general,mul_comm]
  calc
    _ = ∑ _ ∈ V, (Fintype.card (Ω d M):ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ uv ∈ V, (corr d M uv.1 uv.2).re := by
      apply sum_congr rfl
      intro uv huv
      simp only [V,mem_filter] at huv
      rw [corr_eq huv.2,Complex.natCast_re]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (show V ⊆ T ×ˢ T by intro uv huv; simp only [V,mem_filter] at huv; exact huv.1)
      (fun _ _ _ => corr_nonneg _ _ _ _)

lemma critical_grid [NeZero (p^(d*H))] (hp : p.Prime) (hd : 1 ≤ d)
    {L : ℝ} (h : Linear p d H L) (hx : X < p^H) :
    gridMean d (p^(d*H)) (tri d) X ≤ L * (X:ℝ)^tri d := by
  have hh := h id (weight d (p^(d*H))) (wave d (p^(d*H))) (Icc 1 X)
    (fun _ => 1) 1 weight_nonneg (fun _ => zero_le_one) zero_le_one (rich hp _)
    (blocks hd hx)
  simpa [mass,Nat.card_Icc,gridMean,twice_tri,energy] using hh

lemma signal_bound (x : Ω d M) (X : ℕ) :
    ‖signal (wave d M) (Icc 1 X) x‖ ≤ X := by
  unfold signal
  refine (norm_sum_le _ _).trans_eq ?_
  simp [wave_norm,Nat.card_Icc]

lemma below {k : ℕ} (hk : 0<k) (hs : s≤k) :
    gridMean d M s X ^ k ≤ gridMean d M k X ^ s := by
  let a := fun x => ‖signal (wave d M) (Icc 1 X) x‖
  have ht := Holder.sum_pow (Nat.add_sub_of_le hs).symm hk
    (X:=fun x => weight d M x * a x ^ (2*s))
    (Y:=fun x => weight d M x * a x ^ (2*k))
    (Z:=weight d M)
    (fun x => mul_nonneg (weight_nonneg _) (pow_nonneg (norm_nonneg _) _))
    (fun x => mul_nonneg (weight_nonneg _) (pow_nonneg (norm_nonneg _) _))
    weight_nonneg
  have he (x : Ω d M) : (weight d M x * a x ^ (2*s)) ^ k =
      (weight d M x * a x ^ (2*k)) ^ s * weight d M x ^ (k-s) := by
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,show 2*s*k=2*k*s by ring,
      mul_right_comm (weight d M x ^ s),←pow_add,Nat.add_sub_of_le hs]
  simpa only [gridMean,a,weight_sum,one_pow,mul_one] using ht he


lemma above {k : ℕ} (hs : k ≤ s) :
    gridMean d M s X ≤ gridMean d M k X * (X:ℝ)^(2*(s-k)) := by
  unfold gridMean
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_assoc,show 2*s=2*k+2*(s-k) by omega,pow_add]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (signal_bound x X) _)
    (pow_nonneg (norm_nonneg _) _)

lemma grid_nonneg : 0 ≤ gridMean d M s X :=
  sum_nonneg fun _ _ => mul_nonneg (weight_nonneg _) (pow_nonneg (norm_nonneg _) _)

lemma any_s {k : ℕ} {L : ℝ} (hk : 0<k) (hL : 1 ≤ L)
    (h : gridMean d M k X ≤ L * (X:ℝ)^k) (s : ℕ) :
    gridMean d M s X ≤ L * (X:ℝ) ^ (max s (2*s-k)) := by
  have hl := zero_le_one.trans hL
  rcases le_total s k with hs|hs
  · rw [max_eq_left (show 2*s-k≤s by omega)]
    apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
    apply (below hk hs).trans
    apply (pow_le_pow_left₀ grid_nonneg h s).trans
    rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm k s]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hs) (by positivity)
  · apply (above hs).trans
    apply (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (X:ℝ)^(2*(s-k)))).trans_eq
    rw [mul_assoc,←pow_add,show k+2*(s-k)=max s (2*s-k) by omega]

end AllMoments
end OddPowers.VMVT
end
