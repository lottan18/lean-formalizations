import SchurLike.Deletion

/-! Case 2. Carry the remaining factor of d^(1/m) on the right so that
the first and last inequalities also hold when m=1. -/
noncomputable section
open Finset
open scoped Classical
namespace SchurLike
variable {r m d N : ℕ} (φ : ℕ → Fin r) {H : Finset ℕ} {v : ℕ} {c : Fin r}

def Expands (m d : ℕ) (H : Finset ℕ) (v : ℕ) (c : Fin r) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i ≤ m → j ≤ i → (Z φ H v c i j).Nonempty →
    2*radical m d*mass φ m H (Z φ H v c i j) <
      mass φ m H (neighbors φ H c (Z φ H v c i j))

theorem telescope (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hfirst : mass φ m H H - weight φ m H v ≤ d * mass φ m H (neighbors φ H c {v}))
    (hpos : 0 < mass φ m H H - weight φ m H v)
    (hexp : Expands φ m d H v c) (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) :
    ∃ j ≤ i, (Z φ H v c i j).Nonempty ∧
      mass φ m H H - weight φ m H v ≤
        2 * radical m d ^ (m+1-i) * mass φ m H (Z φ H v c i j) := by
  have hr := radical_ge_one m hd
  have hr0 : 0 < radical m d := by linarith
  induction i,hi using Nat.le_induction with
  | base =>
    obtain ⟨j,hj,h⟩ := next_choice φ m H v c 0 0
    simp only [Z_zero] at h
    have h1 := hfirst.trans (mul_le_mul_of_nonneg_left h (by positivity))
    have hmass : 0 < mass φ m H (Z φ H v c 1 j) := by
      by_contra! hn
      exact (hpos.trans_le h1).not_ge
        (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn))
    refine ⟨j,by omega,mass_nonempty φ hmass,?_⟩
    rw [Nat.add_sub_cancel,radical_pow hm]
    linarith only [h1]
  | succ i hi ih =>
    obtain ⟨j,hj,hne,hbound⟩ := ih (by omega)
    obtain ⟨k,hk,h⟩ := next_choice φ m H v c i j
    have hstep := (hexp i j hi (by omega) hj hne).trans_le h
    have hbig : radical m d * mass φ m H (Z φ H v c i j) <
        mass φ m H (Z φ H v c (i+1) k) := by linarith
    have hp := (mul_pos hr0 (mass_pos φ m H hne)).trans hbig
    refine ⟨k,by omega,mass_nonempty φ hp,hbound.trans ?_⟩
    rw [show m+1-i = (m+1-(i+1))+1 by omega,pow_succ,← mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hbig.le (by positivity)

theorem last_comparison {W t w Y : ℝ} (ht : 1 < t) (hw : w ≤ 1/(3*t))
    (hY : W-w ≤ 2*t*Y) (hm : (1+2*t)*Y ≤ 1) : W < 1 := by
  have ht0 : 0 < t := by linarith
  have hY' := (le_div_iff₀ (show 0 < 1+2*t by positivity)).mpr
    (show Y*(1+2*t) ≤ 1 by linarith)
  have hc : 1/(3*t) + 2*t*(1/(1+2*t)) < 1 := by
    field_simp
    linarith
  linarith only [hw,hY,hc,mul_le_mul_of_nonneg_left hY' (show 0 ≤ 2*t by positivity)]

theorem expanding_case (hH : H ⊆ Icc 1 (N+1)) (hm : 1 ≤ m)
    (hfree : ¬Solution φ N m) (hv : v ∈ H) (hd : 1 < degree φ H v)
    (hmin : ∀ x ∈ H, degree φ H v ≤ degree φ H x)
    (hfirst : mass φ m H H - weight φ m H v ≤
      degree φ H v * mass φ m H (neighbors φ H c {v}))
    (hexp : Expands φ m (degree φ H v) H v c)
    (ih : ∀ K : Finset ℕ, K ⊆ H → K.card < H.card → mass φ m K K ≤ 1) :
    mass φ m H H < 1 := by
  let d := degree φ H v
  have hr := radical_gt_one hm hd
  have hw : weight φ m H v ≤ 1/(3*radical m d) := degree_bound m hd.le
  have hw' : weight φ m H v < 1 := hw.trans_lt ((div_lt_one (by
    change 0 < 3*radical m (degree φ H v); linarith)).mpr (by unfold d; linarith))
  by_cases h : mass φ m H H ≤ weight φ m H v
  · exact h.trans_lt hw'
  obtain ⟨j,hj,hne,hY⟩ := telescope φ hm hd.le hfirst
    (sub_pos.mpr (lt_of_not_ge h)) hexp m hm le_rfl
  rw [show m+1-m = 1 by omega,pow_one] at hY
  let Y := Z φ H v c m j
  have hy : Y ⊆ H := Z_subset φ hv _ _
  have hind : Independent φ c Y := lemma_2 φ hH hv hfree le_rfl
  have hc : ∀ x ∈ Y, c ∈ colors φ H x := fun _ hx =>
    (mem_colors φ).mpr (Z_incident φ hv hm hx)
  have hlt := neighbor_proper φ hy hc hind hne
  have hgain := mass_gain φ m hy hind hc (fun x hx => hmin x (hy hx))
  exact last_comparison hr hw hY (hgain.trans (ih Y hy hlt))

end SchurLike
