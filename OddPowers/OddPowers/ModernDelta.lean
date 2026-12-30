import OddPowers.Weyl

/-! # Completion in the shift parameter

We take discrete Fourier transforms on the interval 1,…,P.
The geometric sum estimate and the reciprocal sum bound are the
ones already used for classical differencing in Upstream/Weyl. -/

noncomputable section
open Finset Real CircleMethod
namespace OddPowers.Modern
variable {P q d k s : ℕ} {a : ℤ} {α : ℝ}

theorem geometric {l u : ℕ} (hl : 1 ≤ l) (hu : u ≤ P) (β : ℝ) :
    ‖∑ n ∈ Icc l u, stdExp (n * β)‖ ≤ expSumCap P β := by
  by_cases h : l ≤ u
  · have he : (∑ n ∈ Icc l u, stdExp (n * β)) =
        ∑ n ∈ Ioc ((l:ℤ)-1) (u:ℤ), stdExp (n * β) := by
      apply sum_bij (fun (n : ℕ) _ => (n:ℤ))
      · intro n hn
        rw [mem_Icc] at hn
        rw [mem_Ioc]
        omega
      · exact fun _ _ _ _ h => Int.ofNat_injective h
      · intro b hb
        rw [mem_Ioc] at hb
        exact ⟨b.toNat,mem_Icc.mpr (by omega),by omega⟩
      · intro n _
        simp
    rw [he]
    apply (norm_sum_Ioc_stdExp_le_expSumCap (by omega) β).trans
    apply expSumCap_mono_left
    exact_mod_cast (show (u:ℤ) - (l-1:ℤ) ≤ (P:ℤ) by omega)
  rw [Icc_eq_empty_of_lt (by omega : u < l),sum_empty,norm_zero]
  exact expSumCap_nonneg (by positivity) _

theorem nontrivial {x y : ℕ} (hx : x ∈ Icc 1 P) (hy : y ∈ Icc 1 P) (hne : x ≠ y) :
    stdExp (((x:ℝ)-y)/P) ≠ 1 := by
  rw [mem_Icc] at hx hy
  have hp : 0 < (P:ℝ) := Nat.cast_pos.mpr (by omega)
  intro he
  have h := four_mul_distInt_le_norm_stdExp_sub_one (((x:ℝ)-y)/P)
  rw [he,sub_self,norm_zero] at h
  obtain ⟨m,hm⟩ := distInt_eq_zero_iff.mp (show distInt (((x:ℝ)-y)/P) = 0 by
    linarith [distInt_nonneg (((x:ℝ)-y)/P)])
  rw [div_eq_iff hp.ne'] at hm
  have hh : (x:ℤ)-y = m*P := by exact_mod_cast hm
  rcases lt_trichotomy m 0 with hn|rfl|hn
  · have := mul_le_mul_of_nonneg_right (show m ≤ -1 by omega) (Int.natCast_nonneg P)
    omega
  · simp at hh
    omega
  have := mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (Int.natCast_nonneg P)
  omega

theorem delta {x y : ℕ} (hx : x ∈ Icc 1 P) (hy : y ∈ Icc 1 P) :
    (∑ r ∈ Icc 1 P, stdExp (r * (((x:ℝ)-y)/P))) =
      if x = y then (P:ℂ) else 0 := by
  by_cases e : x = y
  · subst y
    simp [Nat.card_Icc]
  rw [if_neg e]
  have hP : 0 < P := le_trans (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
  let t : ℝ := ((x:ℝ)-y)/P
  have hone : stdExp t ^ P = 1 := by
    rw [← stdExp_nat_mul,show P*t = (↑((x:ℤ)-y):ℝ) by
      unfold t
      push_cast
      rw [mul_div_cancel₀ _ (by positivity : (P:ℝ) ≠ 0)],stdExp_intCast]
  have he : Icc 1 P = Ico 1 (P+1) := by ext; simp
  rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  calc
    _ = stdExp t * ∑ r ∈ range P, stdExp t ^ r := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      rw [stdExp_nat_mul,pow_add,pow_one]
    _ = _ := by rw [geom_sum_eq (nontrivial hx hy e),hone,sub_self,zero_div,mul_zero]

end OddPowers.Modern
end
