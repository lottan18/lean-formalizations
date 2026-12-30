import FunctionFieldBourgain.EpsilonFree

/-! Appendix C, Corollary C.2. The progression on which all higher
terms are constant and the reconstruction of a denominator from the
leading coefficient of the remaining polynomial. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {r : ι → ℕ}

def low (r : ι → ℕ) (j : ℕ) := univ.filter fun i => r i ≤ j

def lowMap (r : ι → ℕ) (j : ℕ) (i : ↥(low r j)) := r i

def lowFreq (r : ι → ℕ) (j : ℕ) (α : ι → Torus F) (i : ↥(low r j)) := α i

def highProduct (r : ι → ℕ) (j : ℕ) (g : ι → F[X]) :=
  ∏ i ∈ univ.filter (fun i => ¬ r i ≤ j), g i

omit [Fintype F] in
theorem high_vanish {α : Torus F} {g G : F[X]} {k n M : ℕ} {L : ℝ}
    (hk : 0 < k) (hg : g ∣ G) (hG : G.Monic)
    (hL : 0 ≤ L) (hM : (M:ℝ)+G.natDegree+L ≤ n) (ha : Accuracy k n L α g)
    {y z : F[X]} (hy : y.degree < ↑M) (hz : z.degree < ↑n) :
    α ((G*y+z)^k) = α (z^k) := by
  have ht : G.natDegree+M ≤ n := by
    have hh : (G.natDegree:ℝ)+M ≤ n := by linarith
    exact_mod_cast hh
  have hu : (G*y).degree < ↑(G.natDegree+M) := by
    have h := deg_reassemble hG (Nat.le_add_right _ M)
      (by rwa [Nat.add_sub_cancel_left] : y.degree < ↑(G.natDegree+M-G.natDegree))
      (b:=0) (by simp)
    rwa [add_zero] at h
  have hdeg := power_change hz hu ht k
  rw [add_comm z] at hdeg
  have hd : g ∣ (G*y+z)^k-z^k :=
    dvd_trans (show g ∣ G*y+z-z by rw [add_sub_cancel_right]; exact dvd_mul_of_dvd_left hg _)
      (sub_dvd_pow_sub_pow _ _ _)
  apply sub_eq_zero.mp
  rw [← map_sub]
  by_cases hh : (G*y+z)^k-z^k = 0
  · simp [hh]
  rw [degree_eq_natDegree hh] at hdeg
  obtain ⟨v,hv⟩ := hd
  have hv' := natDegree_le_of_dvd (show v ∣ (G*y+z)^k-z^k from
    ⟨g,hv.trans (mul_comm _ _)⟩) hh
  have hv₀ : v ≠ 0 := by intro h; rw [h,mul_zero] at hv; exact hh hv
  rw [hv]
  apply ha _ hv₀
  have hx : (v.natDegree:ℝ)+1 ≤ (((k-1)*n+(G.natDegree+M):ℕ):ℝ) := by
    exact_mod_cast (show v.natDegree+1 ≤ _ from hv'.trans_lt (WithBot.coe_lt_coe.mp hdeg))
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_pred hk] at hx
  linarith

theorem high_progression (hr : ∀ i, 0 < r i) {j n M : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hM : (M:ℝ)+(Fintype.card ι+1:ℝ)*L ≤ n)
    {α : ι → Torus F} (h : ∀ i, j+1 ≤ r i → Approx (r i) n L (α i)) :
    ∃ G : F[X], G.Monic ∧ (G.natDegree:ℝ) ≤ Fintype.card ι*L ∧
      ∃ z ∈ ball F n, ‖weyl r n α‖ₑ ≤ ‖av M
        (fun y => character (lowMap r j) (lowFreq r j α) (G*y+z))‖ₑ := by
  choose! g hg hd ha using h
  let S := univ.filter fun i => ¬ r i ≤ j
  let G := highProduct r j g
  have hs (i) (h : i ∈ S) : j+1 ≤ r i := lt_of_not_ge (mem_filter.mp h).2
  have hm : G.Monic := monic_prod_of_monic _ _ fun i h => hg _ (hs i h)
  have hd' : (G.natDegree:ℝ) ≤ Fintype.card ι * L := by
    unfold G highProduct
    rw [natDegree_prod _ _ (fun i h => (hg i (hs i h)).ne_zero),Nat.cast_sum]
    apply (sum_le_sum fun i h => hd _ (hs i h)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hL
  have ht : (G.natDegree:ℝ)+M ≤ n := by linarith
  obtain ⟨z,hz,hz'⟩ := big_progression hm (show G.natDegree+M ≤ n by exact_mod_cast ht)
    (character r α)
  let c := traceCharacter F (∑ i ∈ S, α i (z^(r i)))
  refine ⟨G,hm,hd',z,hz,hz'.trans (le_of_eq (av_unit (c:=c) (AddChar.norm_apply _ _) ?_))⟩
  intro y hy
  unfold character phase dotResidue c
  rw [← AddChar.map_add_eq_mul]
  congr 1
  rw [← sum_filter_add_sum_filter_not univ (fun i => r i ≤ j),add_comm]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i hi
    exact high_vanish (hr i) (dvd_prod_of_mem g hi) hm hL (by change (M:ℝ)+G.natDegree+L ≤ n; linarith)
      (ha i (hs i hi)) (mem_ball.mp hy) (mem_ball.mp hz)
  · exact (sum_coe_sort (low r j) (fun i => α i ((G*y+z)^r i))).symm

omit [Fintype F] in
theorem approx_mono {α : Torus F} {k n : ℕ} {L K : ℝ}
    (ha : Approx k n L α) (h : L ≤ K) : Approx k n K α := by
  obtain ⟨g,hm,hd,hu⟩ := ha
  exact ⟨g,hm,hd.trans h,fun f hf ht => hu _ hf (by linarith)⟩

omit [Fintype F] in
theorem restore_approx {α : Torus F} {g : F[X]} {k M n : ℕ} {L K : ℝ}
    (hg : g.Monic) (h₁ : L + k*(g.natDegree:ℝ) ≤ K)
    (h₂ : L + k*((n:ℝ)-M) ≤ K) (ha : Approx k M L (multiplyFreq α (g^k))) :
    Approx k n K α := by
  obtain ⟨u,hm,hd,hu⟩ := ha
  refine ⟨u*g^k,hm.mul (hg.pow _),?_,?_⟩
  · rw [natDegree_mul hm.ne_zero (pow_ne_zero _ hg.ne_zero),natDegree_pow,Nat.cast_add,
      Nat.cast_mul]
    linarith
  · intro f hf ht
    have he := hu f hf (by linarith)
    rw [multiplyFreq_apply,← mul_assoc,mul_comm (g^k)] at he
    exact he

end FunctionFieldBourgain
