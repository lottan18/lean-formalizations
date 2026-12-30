import FunctionFieldBourgain.Short

/-! Appendix C. The two foliations used to remove ε: first bound Δ
using the oscillatory integral, then bound the degree of the denominator
using the cited preliminary Weyl estimate on residue classes. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ} [Fact p.Prime]
  {r : ι → ℕ}

theorem gap_of_witness {β : Torus F} {x : F[X]} {m : ℕ}
    (hx : x.natDegree < m) (hh : β x ≠ 0) :
    ∃ d, m ≤ x.natDegree+1+d ∧ CoeffGap m d β := by
  let P (j : ℕ) := ¬ Close (j+1) β
  have he : ∃ j, P j := ⟨x.natDegree,fun h => hh (h x (mem_ball.mpr
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))))⟩
  have h₁ : Nat.find he ≤ x.natDegree := Nat.find_min' he (fun h => hh (h x (mem_ball.mpr
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))))))
  refine ⟨m-(Nat.find he+1),by omega,?_,?_⟩
  · rw [show m-(m-(Nat.find he+1)+1) = Nat.find he by omega]
    by_cases hz : Nat.find he = 0
    · rw [hz]
      intro f hf
      by_cases h : f = 0
      · simp [h]
      have h₀ := mem_ball.mp hf
      rw [degree_eq_natDegree h] at h₀
      exact False.elim (Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp h₀))
    · have hu := Nat.find_min he (show Nat.find he-1 < Nat.find he by omega)
      unfold P at hu
      rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he),not_not] at hu
      exact hu
  · rw [Nat.sub_sub_self (show Nat.find he+1 ≤ m by omega)]
    exact Nat.find_spec he

theorem residue_close {α : Torus F} {g : F[X]} {k n w : ℕ} {L : ℝ}
    (hg : g.Monic) (h : Accuracy k n L α g)
    (hw : (w:ℝ)+L ≤ (k:ℝ)*n + g.natDegree) :
    Close w (α-roundFrac α g) := by
  intro x hx
  by_cases hz : x = 0
  · simp [hz]
  have ht := mem_ball.mp hx
  rw [degree_eq_natDegree hz] at ht
  have hu : (x.natDegree:ℝ)+1 ≤ w := by
    exact_mod_cast (show x.natDegree+1 ≤ w from WithBot.coe_lt_coe.mp ht)
  exact sub_eq_zero.mpr (accuracy_residue hg h hz (by linarith))

theorem gap_small {α : Torus F} {g : F[X]} {k n d : ℕ} {L : ℝ}
    (hg : g.Monic) (hk : 0 < k) (h : Accuracy k n L α g)
    (hl : L < n) (hd : CoeffGap (k*n) d (α-roundFrac α g)) : d < n-g.natDegree := by
  by_contra! he
  apply hd.2
  apply residue_close hg h
  have ht : k*n-d + n ≤ k*n+g.natDegree := by have := Nat.le_mul_of_pos_left n hk; omega
  have hv : (↑(k*n-d):ℝ)+n ≤ (k:ℝ)*n+g.natDegree := by exact_mod_cast ht
  linarith

theorem upgrade {α : Torus F} {g : F[X]} {k n : ℕ} {L : ℝ} (hg : g.Monic)
    (hl : g.natDegree ≤ L)
    (h : ∀ d, CoeffGap (k*n) d (α-roundFrac α g) → (d:ℝ)+g.natDegree < L) :
    Approx k n L α := by
  refine ⟨g,hg,hl,?_⟩
  intro x hx ht
  by_contra! he
  have h₀ : (α-roundFrac α g) (g*x) ≠ 0 := by
    rw [LinearMap.sub_apply,roundFrac_killed α hg _ (dvd_mul_right _ _),sub_zero]
    exact he
  have hh : (g*x).natDegree < k*n := by
    rw [natDegree_mul hg.ne_zero hx]
    have : (g.natDegree:ℝ)+x.natDegree < (k:ℝ)*n := by linarith
    exact_mod_cast this
  obtain ⟨d,hd,hu⟩ := gap_of_witness hh h₀
  rw [natDegree_mul hg.ne_zero hx] at hd
  have hv : (k:ℝ)*n ≤ (g.natDegree:ℝ)+x.natDegree+1+d := by exact_mod_cast hd
  linarith [h d hu]

theorem phase_split (r : ι → ℕ) (α : ι → Torus F) (i : ι) (γ : Torus F) (x : F[X]) :
    character r α x = traceCharacter F (γ (x^(r i))) *
      character r (update α i (α i-γ)) x := by
  unfold character phase dotResidue
  rw [← AddChar.map_add_eq_mul]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j =>
    update α i (α i-γ) j (momentCurve r x j)) (mem_univ i)]
  have hh : ∑ j ∈ univ.erase i, update α i (α i-γ) j (momentCurve r x j) =
      ∑ j ∈ univ.erase i, α j (momentCurve r x j) :=
    sum_congr rfl (fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
  rw [hh,update_self,LinearMap.sub_apply]
  unfold momentCurve
  abel

theorem foliate_first {α : ι → Torus F} {n : ℕ} (i : ι) {g : F[X]}
    (hg : g.Monic) (hn : g.natDegree ≤ n) :
    ∃ z ∈ ball F g.natDegree, ‖weyl r n α‖ₑ ≤ ‖av (n-g.natDegree)
      (fun y => character r (update α i (α i-roundFrac (α i) g)) (g*y+z))‖ₑ := by
  obtain ⟨z,hz,he⟩ := big_block hg hn (character r α)
  let γ := roundFrac (α i) g
  have hh (y : F[X]) : γ ((g*y+z)^(r i)) = γ (z^(r i)) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact roundFrac_killed _ hg _ (dvd_trans
      (show g ∣ g*y+z-z by rw [add_sub_cancel_right]; exact dvd_mul_right _ _)
      (sub_dvd_pow_sub_pow _ _ _))
  refine ⟨z,hz,he.trans (le_of_eq (av_unit
    (c:=traceCharacter F (γ (z^(r i)))) (AddChar.norm_apply _ _) ?_))⟩
  intro y _
  rw [phase_split r α i γ,hh]

theorem foliate_second (hr : ∀ i, 0 < r i) {α : ι → Torus F} {n : ℕ} (i : ι)
    {g : F[X]} {L : ℝ} (hg : g.Monic) (hn : g.natDegree ≤ n)
    (hl : L < n) (ha : Accuracy (r i) n L (α i) g) :
    ∃ y ∈ ball F (n-g.natDegree), ‖weyl r n α‖ₑ ≤
      ‖av g.natDegree (fun z => character r (update α i (roundFrac (α i) g)) (1*z+g*y))‖ₑ := by
  obtain ⟨y,hy,he⟩ := big_residue hg hn (character r α)
  let β := α i - roundFrac (α i) g
  have ht : (g*y).degree < ↑n := by
    have hh := deg_reassemble hg hn (mem_ball.mp hy) (b:=0) (by simp)
    rwa [add_zero] at hh
  have hc : Close ((r i-1)*n+g.natDegree) β := by
    apply residue_close hg ha
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (hr i),Nat.cast_one]
    linarith
  refine ⟨y,hy,he.trans (le_of_eq (av_unit
    (c:=traceCharacter F (β ((g*y)^(r i)))) (AddChar.norm_apply _ _) ?_))⟩
  intro z hz
  have hh : β ((g*y+z)^(r i)) = β ((g*y)^(r i)) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hc _ (mem_ball.mpr (power_change ht (mem_ball.mp hz) hn _))
  rw [phase_split r α i β,hh,show α i-β = roundFrac (α i) g by unfold β; abel,
    one_mul,add_comm z]

end FunctionFieldBourgain
