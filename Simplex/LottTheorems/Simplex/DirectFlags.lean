import LottTheorems.Simplex.DirectTransport
import LottTheorems.Simplex.DirectFrames

/-! An elementary two-height flag count over ℤⁿ, independent of mean value formulas.

Choose any sufficiently large M and send each reduced complete flag through
M^(n*n) integral frames. Their last lattices recover the frames. The two
prescribed sublattices are then recoverable by pulling back the corresponding
prefixes. The frame volume cancels from the chain bound exactly. -/
namespace LottTheorems.Simplex
open SimplexDensity.LatticeGeometry SimplexDensity.LatticeCount Module Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

theorem direct_finite_flags {n r s : ℕ} (hr : 0 < r) (hs : r < s) (hn : s < n)
    {H J : ℝ} (hh : 1 ≤ H) (hj : 1 ≤ J) {I : Type} [Fintype I]
    (p : I → BoundedPrimitiveFlags n r s H J) (hi : Function.Injective p) :
    (Fintype.card I:ℝ) ≤ directTotalCost n (directFrameConstant n) * H^s * J^(n-r) := by
  choose F hf₀ hfr hfs hfn hfrk hstep hcap using fun i => direct_complete hr hs hn (p i)
  let D := directCap r s n H J
  have hd (k) : 1 ≤ D k := directCap_one _ _ _ _ _ _
  obtain ⟨M,hM⟩ := exists_nat_ge (1 + ∑ i ∈ range n, D i)
  have hm' : 1 ≤ (M:ℝ) := le_trans (le_add_of_nonneg_right
    (sum_nonneg fun k _ => zero_le_one.trans (hd k))) hM
  have hm : 1 ≤ M := by exact_mod_cast hm'
  have hm₀ : 0 < (M:ℝ) := zero_lt_one.trans_le hm'
  have hu (k : ℕ) (hk : k < n) : D k ≤ M := by
    have ha := single_le_sum (f:=D) (fun i _ => zero_le_one.trans (hd i)) (mem_range.mpr hk)
    exact ha.trans ((le_add_of_nonneg_left zero_le_one).trans hM)
  obtain ⟨A,ha⟩ := direct_frames n M hm
  let G (u : DirectFrame.Code n M × I) (k : ℕ) := (F u.2 k).map (A u.1).z
  have hg : Function.Injective (fun u => DirectPrefix n (G u)) := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have h (k) (hk : k ≤ n) : (F x k).map (A i).z = (F y k).map (A j).z :=
      congrFun he ⟨k,by omega⟩
    have heq := h n le_rfl
    rw [hfn,hfn] at heq
    have hij : i = j := ha heq
    subst j
    have he' (k) (hk : k ≤ n) := Submodule.map_injective_of_injective ((A i).zinj hm) (h k hk)
    refine Prod.ext rfl (hi (Subtype.ext (PrimitiveFlag.ext ?_ ?_)))
    · exact (hfr x).symm.trans ((he' r (by omega)).trans (hfr y))
    · exact (hfs x).symm.trans ((he' s hn.le).trans (hfs y))
  have had (u) : DirectAdmissible n (G u) :=
    (A u.1).chain_admissible hm (hf₀ u.2) (hfrk u.2) (hstep u.2)
      (fun k hk => (hcap u.2 k hk).trans (hu k hk))
  let B := directFrameConstant n * (M:ℝ)
  have hb : 1 ≤ B := one_le_mul_of_one_le_of_one_le (directFrameConstant_one _) hm'
  have hbound (u) (k) (hk : k ≤ n) : latticeDet (G u k) ≤ B^k * latticeDet (F u.2 k) :=
    (A u.1).chain_bound hm (hf₀ u.2) (hstep u.2) k hk
  have hc := direct_chains (le_refl n) (fun k => B^k * D k)
    (fun k => one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) (hd k)) G hg had
    (fun u k hk => (hbound u k hk.le).trans
      (mul_le_mul_of_nonneg_left (hcap u.2 k hk) (zero_le_one.trans (one_le_pow₀ hb))))
    (B^n) (one_le_pow₀ hb) (fun u => (hbound u n le_rfl).trans_eq (by
      rw [hfn,direct_top_det,mul_one]))
  have hcard : Fintype.card (DirectFrame.Code n M × I) = M^(n*n) * Fintype.card I := by
    simp [DirectFrame.Code,pow_mul]
  rw [hcard,Nat.cast_mul,Nat.cast_pow] at hc
  exact le_of_mul_le_mul_left
    (hc.trans_eq (directTotalCost_eq hr hs hn hh hj (directFrameConstant n) M)) (by positivity)

/-- The two-height estimate on the fixed integer lattice. -/
theorem direct_two_height {n r s : ℕ} (hr : 0 < r) (hs : r < s) (hn : s < n) :
    TwoHeightFlagCountBound n r s (directTotalCost n (directFrameConstant n)) := by
  intro H J hh hj
  let X := BoundedPrimitiveFlags n r s H J
  have hf : Finite X := by
    by_contra! hi
    let _ : Infinite X := hi
    obtain ⟨m,hm⟩ := exists_nat_gt (directTotalCost n (directFrameConstant n)*H^s*J^(n-r))
    let e : Fin m ↪ X := (Fin.valEmbedding : Fin m ↪ ℕ).trans (Infinite.natEmbedding X)
    have h := direct_finite_flags hr hs hn hh hj e e.injective
    rw [Fintype.card_fin] at h
    exact not_lt_of_ge h hm
  let _ : Fintype X := Fintype.ofFinite X
  refine ⟨hf,?_⟩
  change (Nat.card X:ℝ) ≤ _
  rw [Nat.card_eq_fintype_card]
  exact direct_finite_flags hr hs hn hh hj (id : X → X) Function.injective_id

end
end LottTheorems.Simplex
