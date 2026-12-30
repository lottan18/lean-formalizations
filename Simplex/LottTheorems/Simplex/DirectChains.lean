import LottTheorems.Simplex.DirectDyadic

/-! Counting increasing integral chains one lattice at a time. -/
namespace LottTheorems.Simplex
open Finset SimplexDensity.LatticeGeometry Module
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

theorem direct_chains {n j : ℕ} (hj : j ≤ n) (D : ℕ → ℝ) (hd : ∀ k, 1 ≤ D k) :
    ∀ {I : Type} [Fintype I] (F : I → ℕ → DirectLattice n)
      (_ : Function.Injective (fun i => DirectPrefix j (F i)))
      (_ : ∀ i, DirectAdmissible j (F i)) (_ : ∀ i k, k < j → latticeDet (F i k) ≤ D k)
      (B : ℝ) (_ : 1 ≤ B) (_ : ∀ i, latticeDet (F i j) ≤ B),
      (Fintype.card I:ℝ) ≤ directChainCost n j * (∏ k ∈ range j, (D k)^2) * B^(n-j+1) := by
  induction j with
  | zero =>
    intro I _ F hi ha _ B hb _
    have hs : Subsingleton I := by
      constructor
      intro i k
      apply hi
      funext x
      have hx : x.val = 0 := by omega
      simp only [DirectPrefix,hx,(ha _).1]
    simpa [directChainCost] using le_trans
      (by exact_mod_cast (Fintype.card_le_one_iff_subsingleton.mpr hs) : (Fintype.card I:ℝ) ≤ 1)
      (one_le_pow₀ hb (n:=n-0+1))
  | succ j ih =>
    intro I _ F hi ha hl B hb hu
    let R := Set.range (fun i => DirectPrefix j (F i))
    let _ : Fintype R := Fintype.ofFinite R
    let m : I → R := fun i => ⟨DirectPrefix j (F i),i,rfl⟩
    let f (r : R) := r.property.choose
    have hf (r : R) : DirectPrefix j (F (f r)) = r.val := r.property.choose_spec
    have he (r : R) (i) (h : m i = r) (k : ℕ) (hk : k ≤ j) :
        F i k = F (f r) k := by
      exact congrFun ((show DirectPrefix j (F i) = r.val by rw [← h]).trans
        (hf r).symm) ⟨k,by omega⟩
    let C := directChainCost n j * (∏ k ∈ range j, (D k)^2)
    let w (r : R) := latticeDet (F (f r) j)
    have hC : 0 ≤ C := mul_nonneg (directChainCost_pos _ _).le
      (prod_nonneg fun _ _ => sq_nonneg _)
    have hw (x : ℝ) (hx : 1 ≤ x) : (Fintype.card {r // w r ≤ x}:ℝ) ≤ C*x^(n-j-1+2) := by
      rw [show n-j-1+2=n-j+1 by omega]
      refine ih (by omega) (fun r : {r // w r ≤ x} => F (f r.val)) ?_ ?_
        (fun r k hk => hl _ _ (by omega)) x hx (fun r => r.property)
      · intro r s h
        exact Subtype.ext (Subtype.ext ((hf r.val).symm.trans (h.trans (hf s.val))))
      · intro r
        have h := ha (f r.val)
        exact ⟨h.1,fun k hk => h.2.1 _ (by omega),fun k hk => h.2.2 _ (by omega)⟩
    have hsum := direct_dyadic (n-j-1) w hC (hd j) (fun _ => latticeDet_ge_one _)
      (fun r => hl _ j (Nat.lt_succ_self _)) hw
    have hsingle (r : R) :
        (Fintype.card {i // m i = r}:ℝ) ≤ directCost n j * B^(n-j) * (w r^(n-j-1))⁻¹ := by
      refine direct_step_cost (by omega : j < n) (F (f r) j) ((ha _).2.1 _ (by omega))
        (fun i : {i // m i = r} => F i.val (j+1)) ?_ ?_ hb (fun i => hu i.val)
      · intro i k h
        apply Subtype.ext
        apply hi
        funext a
        by_cases h₀ : a.val = j+1
        · simp only [DirectPrefix,h₀,h]
        exact (he r _ i.property a.val (by omega)).trans (he r _ k.property _ (by omega)).symm
      · intro i
        rw [← he r _ i.property j le_rfl]
        exact (ha _).2.2 j (by omega)
    have hs : (Fintype.card I:ℝ) = ∑ r : R, (Fintype.card {i // m i = r}:ℝ) := by
      simpa using (Fintype.sum_fiberwise m (fun _ => (1:ℝ))).symm
    rw [hs]
    have hp := directCost_pos n j
    have hb' := zero_le_one.trans hb
    refine (sum_le_sum (fun r _ => hsingle r)).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    rw [prod_range_succ,directChainCost,show n-(j+1)+1 = n-j by omega]
    dsimp only [C]
    ring

end
end LottTheorems.Simplex
