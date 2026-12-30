import FunctionFieldSarkozy.TailShell

/-! Lemma 9.2. Summing the estimates over the first two moduli. -/
namespace FunctionFieldSarkozy.Paper.Tail
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {m : ℕ} {r x y z : K[X]} {D : ℝ}

abbrev Three (K : Type*) [Field K] := K[X] × K[X] × K[X]
def mass (r : K[X]) (p : Three K) := tau r^3 * W p.1 * W p.2.1 * W p.2.2

def Oriented (m : ℕ) (r : K[X]) (p : Three K) : Prop :=
  Good m p.1 ∧ Good m p.2.1 ∧ Good m p.2.2 ∧ p.1.natDegree = m ∧
    p.1 ∣ r*p.2.1*p.2.2 ∧ p.2.2 ∣ r*p.1*p.2.1

theorem H_sum (hd : Series.DivisorLimit K m D) (hr : Good m r)
    (S : Finset K[X]) (hs : ∀ x ∈ S, Good m x) :
    ∑ x ∈ S, H x r ≤ D * L K m := by
  apply (gcd_sum S (fun x h => ⟨(hs x h).1.ne_zero,(hs x h).2.2⟩) hr.1 hr.2.1).trans
  apply mul_le_mul_of_nonneg_right _ (L_pos K m).le
  apply le_trans _ (tau_le hd hr)
  unfold tau
  exact_mod_cast divisorPool_card r

theorem second_sum (hd : Series.DivisorLimit K m D) (hr : Good m r) (hx : Good m x)
    (U : Finset (Three K)) (hu : ∀ p ∈ U, Oriented m r p ∧ p.1 = x) :
    ∑ p ∈ U, mass r p ≤ (D^21 / (Fintype.card K:ℝ)^m * H x r) * (D * L K m) := by
  let V := U.image (fun p => p.2.1)
  have hv (p) (h : p ∈ U) : p.2.1 ∈ V := mem_image_of_mem _ h
  have hy (y) (h : y ∈ V) : Good m y := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (hu p hp).1.2.1
  have hD := (tau_pos _).trans_le (tau_le hd hr)
  have hp : 0 < (Fintype.card K:ℝ)^m := by positivity
  rw [← sum_fiberwise_of_maps_to hv]
  apply le_trans _ (mul_le_mul_of_nonneg_left (H_sum hd hx V hy)
    (mul_nonneg (div_nonneg (pow_nonneg hD.le 21) hp.le) (H_pos _ _).le))
  rw [mul_sum]
  apply sum_le_sum
  intro y h
  let T := U.filter (fun p => p.2.1 = y)
  let S := T.image (fun p => p.2.2)
  have he (p) (hp : p ∈ T) : p = (x,y,p.2.2) := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact Prod.ext (hu p ha).2 (Prod.ext hb rfl)
  have hs (z) (hz : z ∈ S) : Oriented m r (x,y,z) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    rw [← he p hp]
    exact (hu _ (mem_filter.mp hp).1).1
  have hm : x.natDegree = m := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    rw [← (hu p hp).2]
    exact (hu p hp).1.2.2.2.1
  apply le_trans _ (third_sum hd hr hx (hy y h) hm S fun z hz =>
    ⟨(hs z hz).2.2.1,(hs z hz).2.2.2.2⟩)
  apply le_of_eq
  change ∑ p ∈ T, mass r p = _
  unfold S
  rw [sum_image]
  · refine sum_congr rfl ?_
    intro p hp
    have hh := (mem_filter.mp hp)
    unfold mass
    rw [(hu _ hh.1).2,hh.2]
  · exact fun p hp q hq h => (he p hp).trans ((congrArg (fun z => (x,y,z)) h).trans (he q hq).symm)

theorem oriented_sum (hd : Series.DivisorLimit K m D) (hr : Good m r)
    (U : Finset (Three K)) (hu : ∀ p ∈ U, Oriented m r p) :
    ∑ p ∈ U, mass r p ≤ D^23 * (L K m)^2 / (Fintype.card K:ℝ)^m := by
  let V := U.image Prod.fst
  have hv (p) (h : p ∈ U) : p.1 ∈ V := mem_image_of_mem _ h
  have hx (x) (h : x ∈ V) : Good m x := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (hu p hp).1
  have hD := (tau_pos _).trans_le (tau_le hd hr)
  have hL := L_pos K m
  rw [← sum_fiberwise_of_maps_to hv]
  calc
    _ ≤ ∑ x ∈ V, D^21 / (Fintype.card K:ℝ)^m * H x r * (D * L K m) := by
      refine sum_le_sum ?_
      intro x h
      exact second_sum hd hr (hx x h) _ (fun p hp =>
        ⟨hu p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
    _ = D^21 / (Fintype.card K:ℝ)^m * (∑ x ∈ V, H x r) * (D * L K m) := by
      rw [← sum_mul,← mul_sum]
    _ ≤ D^21 / (Fintype.card K:ℝ)^m * (D * L K m) * (D * L K m) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (H_sum hd hr V hx)
        (by positivity)) (mul_nonneg hD.le hL.le)
    _ = _ := by ring

end
end FunctionFieldSarkozy.Paper.Tail
