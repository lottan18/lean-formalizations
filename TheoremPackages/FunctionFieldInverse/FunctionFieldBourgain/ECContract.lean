import FunctionFieldBourgain.ECGain

/-! Finite iteration at a fixed accuracy. The moment order may increase
as the tolerance decreases. For the inverse estimate we shall need only
one tolerance depending on the list of exponents. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset LLWProof Filter
open scoped Classical
variable {F ι I : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype I] {p k n m s : ℕ}
    [Fact p.Prime] [CharP F p] {r : ι → ℕ} {w z : F[X]}

variable {a b δ : ℝ}

theorem prime_at_scale (F : Type*) [Field F] [Fintype F] (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∃ w : F[X], Irreducible w ∧ w.Monic ∧ w.natDegree ≤ n ∧
      n ≤ k*w.natDegree ∧ k*w.natDegree ≤ n+k := by
  obtain ⟨M,h⟩ := eventually_atTop.mp (prime_count F 1 Nat.one_pos)
  filter_upwards [eventually_gt_atTop (M*k)] with n hn
  let m := (n-1)/k+1
  have hp : 0 < m := Nat.succ_pos _
  have hM : M ≤ m := Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hk).mpr (by omega))
  have hl := h m hM 1 monic_one (by simp)
  have he : 0 < ((primePool m (1:F[X])).card:ℝ) :=
    lt_of_lt_of_le (by positivity) hl
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.cast_pos.mp he)
  obtain ⟨_,hm,hdeg,hi,_⟩ := mem_filter.mp hw
  refine ⟨w,hi,hm,?_⟩
  rw [hdeg,Nat.mul_comm k]
  have hm₁ := Nat.div_le_self (n-1) k
  have hm₂ := Nat.div_mul_le_self (n-1) k
  have hm₃ := (Nat.div_lt_iff_lt_mul hk).mp (show (n-1)/k < m from Nat.lt_succ_self _)
  unfold m at *
  rw [Nat.add_mul,one_mul]
  rw [Nat.add_mul,one_mul] at hm₃
  omega

def Saving (F : Type*) [Field F] [Fintype F] (p : ℕ) (r : ι → ℕ) (s : ℕ) (a : ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, J F p r s n ≤ B*(Fintype.card F:ℝ)^((2*(s:ℝ)-a)*n)

omit [Fact p.Prime] [CharP F p] in
lemma saving_eventually {B : ℝ} (hB : 0 < B)
    (h : ∀ᶠ n : ℕ in atTop, J F p r s n ≤ B*(Fintype.card F:ℝ)^((2*(s:ℝ)-a)*n)) :
    Saving F p r s a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let f := fun n : ℕ => J F p r s n / (Fintype.card F:ℝ)^((2*(s:ℝ)-a)*n)
  obtain ⟨m,_,hm⟩ := exists_max_image (range (N+1)) f (nonempty_range_iff.mpr (by omega))
  refine ⟨max B (f m),lt_max_of_lt_left hB,fun n => ?_⟩
  rcases le_total N n with hn | hn
  · exact (hN n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (div_le_iff₀ (by positivity)).mp
      ((hm n (mem_range.mpr (by omega))).trans (le_max_right _ _))

omit [Fact p.Prime] in
lemma initial (F : Type*) [Field F] [Fintype F] (p : ℕ) (r : ι → ℕ) (s : ℕ) :
    Saving F p r s 0 := by
  refine ⟨1,zero_lt_one,fun n => (J_trivial F p r s n).trans_eq ?_⟩
  rw [one_mul,sub_zero,← Real.rpow_natCast]
  push_cast
  rfl

theorem step (hk : 0 < height p r) (hr : 0 < rankSize p r)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (ha : a ≤ weight p r - δ)
    (hb : b ≤ a + δ/height p r) (h : Saving F p r s a) :
    Saving F p r (rankSize p r + s) b := by
  obtain ⟨B,hB,h⟩ := h
  have hq : 1 < (Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
  let D : ℝ := 2*(height p r : ℝ)^(rankSize p r)
  let E : ℝ := ((∏ i : Keys p r, i.val : ℕ) : ℝ)
  let C := 2 * (D^2*B + E*B*(Fintype.card F:ℝ)^(rankSize p r*height p r))
  have hC : 0 < C := by unfold C D E; positivity
  apply saving_eventually hC
  filter_upwards [prime_at_scale F hk] with n hprime
  obtain ⟨w,hw,hm,hn,hN,hn'⟩ := hprime
  apply (recurrence hw hm hn hk hN s).trans
  have hsing : ((singular p r n w).card:ℝ) ≤ D * (Fintype.card F:ℝ)^
      ((n-w.natDegree)*rankSize p r + w.natDegree*(rankSize p r-1)) := by
    unfold D
    exact_mod_cast singular_bound hw hm hn hk
  exact gain hq hr hk hn hN hn' (weight_le p r) hδ hδ' ha hb hB (by unfold E; positivity : 0 ≤ E)
    (Nat.cast_nonneg _) hsing (J_nonneg _ _ _ _ _) (h n) (h (n-w.natDegree))

/-- Enough of LLW Theorem 2.5 for the fixed-accuracy stage of Appendix C.
Each step adds r variables and improves the saving by δ/k until W−δ. -/
theorem high_moment (F : Type*) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (r : ι → ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ s : ℕ, 0 < s ∧ ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      J F p r s n ≤ B * (Fintype.card F:ℝ)^(((2*s:ℕ) - (weight p r:ℝ) + δ)*n) := by
  by_cases hk : height p r < 2
  · exact ⟨1,Nat.one_pos,1,zero_lt_one,fun n => by
      rw [one_mul]; exact J_small hδ hk Nat.one_pos n⟩
  have hk' : 0 < height p r := by omega
  have hne : (independent p r).Nonempty := by
    by_contra hem
    simp [height,not_nonempty_iff_eq_empty.mp hem] at hk'
  have hr : 0 < rankSize p r := by rw [rankSize,Fintype.card_coe]; exact card_pos.mpr hne
  obtain ⟨i,hi⟩ := hne
  have hW : (1:ℝ) ≤ weight p r := by
    exact_mod_cast ((independent_pos hi).trans_le
      (single_le_sum (f:=fun j : ℕ => j) (fun j _ => Nat.zero_le _) hi))
  let H := (weight p r:ℝ) - δ
  let c := δ / (height p r:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hh (j : ℕ) : ∃ s : ℕ, 0 < s ∧ Saving F p r s (min H (j*c)) := by
    induction j with
    | zero =>
      rw [Nat.cast_zero,zero_mul,min_eq_right (by unfold H; linarith : 0 ≤ H)]
      exact ⟨1,Nat.one_pos,initial F p r 1⟩
    | succ j ih =>
      obtain ⟨s,hs,h⟩ := ih
      refine ⟨rankSize p r+s,by omega,step hk' hr hδ hδ' (min_le_left _ _) ?_ h⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      change min H (j*c+c) ≤ min H (j*c) + c
      rw [← min_add_add_right]
      exact min_le_min (le_add_of_nonneg_right hc.le) le_rfl
  obtain ⟨j,hj⟩ := exists_nat_gt (H/c)
  obtain ⟨s,hs,h⟩ := hh j
  rw [min_eq_left ((div_lt_iff₀ hc).mp hj).le] at h
  obtain ⟨B,hB,h⟩ := h
  refine ⟨s,hs,B,hB,fun n => (h n).trans_eq ?_⟩
  unfold H
  rw [Nat.cast_mul,Nat.cast_ofNat,sub_sub_eq_add_sub]
  ring_nf

end FunctionFieldBourgain.EC
