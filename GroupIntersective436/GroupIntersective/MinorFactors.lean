import GroupIntersective.PhaseChange

/-! Control the factors hidden by o(1) uniformly in the auxiliary
polynomial, the density parameter, and the partial-sum endpoint. -/
noncomputable section
open Real Polynomial Filter
namespace GroupIntersective

theorem minor_factors {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {ε E B C η : ℝ} (he : 0 < ε) (hE : 1 ≤ E)
    (hB : 0 < B) (hC : 0 < C) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ ℓ : ℕ, 0 < ℓ → (ℓ:ℝ) ≤ weylCutoff ε X →
      let Z := weylCutoff ε X
      let k := h.natDegree
      let K := (2^k:ℕ)
      let b := ((auxiliary hi ℓ).leadingCoeff:ℝ)
      let j := J (auxiliary hi ℓ) (sieveCutoff X)
      1 ≤ b ∧ b*(2*Z)^k ≤ X^((1:ℝ)/2) ∧
      ∀ N : ℝ, 2 ≤ N → N ≤ X →
        let T := weylT k X b N
        (4*E*T*Z)^K*Z ≤ X^((1:ℝ)/2/k) ∧
        (4*E*T*(C*j))^K * (b*(2*(C*j))^k + B*j + 1) ≤ X^(η/2) := by
  obtain ⟨L,hL,hJL⟩ := J_le hi hk
  let k := h.natDegree
  let K := (2^k:ℕ)
  have hk0 : 0 < k := by unfold k; omega
  have he0 : 0 < E := by linarith
  let Z := weylCutoff ε
  let j := fun X => L*(log X)^(k-1)
  have hZ := Subpower.weyl he
  have hb := bMax_slow h he
  have ht := TMax_slow h he
  have hj : Subpower j := (Subpower.const hL.le).mul (Subpower.log.pow _)
  have h2 := Subpower.const (by norm_num : (0:ℝ) ≤ 2)
  have hH := (Subpower.const hC.le).mul hj
  have hT := (Subpower.const (by positivity : 0 ≤ 4*E)).mul ht
  have hsmall := hb.mul ((h2.mul hZ).pow k)
  have hsize := ((hT.mul hZ).pow K).mul hZ
  have hsuffix := ((hT.mul hH).pow K).mul (((hb.mul ((h2.mul hH).pow k)).add
    ((Subpower.const hB.le).mul hj)).add (Subpower.const zero_le_one))
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually_ge_atTop 1,
      hb 1 one_pos,hsmall (1/2) (by positivity),hsize (1/2/k) (by positivity),
      hsuffix (η/2) (by positivity)] with X hX hlog hbX hsm hsizeX hsuf
  intro ℓ hℓ hle z _ _ b J₀
  have hz : 0 < z := exp_pos _
  have hbl : 1 ≤ b := by
    unfold b
    exact_mod_cast (show (1:ℤ) ≤ _ from auxiliary_leading_pos hi hℓ (PositiveShape.leading_pos hk hs))
  have hb0 : 0 < b := by linarith
  have hbu : b ≤ bMax h ε X := b_le hi hk hℓ hle
  have hbX' : b ≤ X := hbu.trans (by simpa using hbX.2)
  have hJ : 0 < J₀ := J_pos (show 2 ≤ (auxiliary hi ℓ).natDegree by
    rwa [auxiliary_degree hi hℓ]) _
  have hju : J₀ ≤ j X := hJL ℓ hℓ X hlog
  refine ⟨hbl,(mul_le_mul_of_nonneg_right hbu (by positivity)).trans hsm.2,?_⟩
  intro N hN hn T
  have ht0 : 0 < T := one_pos.trans_le (weylT_ge hk hlog hbl hN)
  have htu : T ≤ TMax h ε X := T_le hX hbl hbu hbX' (by linarith) hn hlog
  have ht' := ht0.trans_le htu
  have hj' := hJ.trans_le hju
  have hb' := hb0.trans_le hbu
  constructor
  · refine le_trans ?_ hsizeX.2
    change (4*E*T*z)^K*z ≤ (4*E*TMax h ε X*z)^K*z
    gcongr
  · refine le_trans ?_ hsuf.2
    change (4*E*T*(C*J₀))^K * (b*(2*(C*J₀))^k + B*J₀ + 1) ≤
      (4*E*TMax h ε X*(C*j X))^K * (bMax h ε X*(2*(C*j X))^k + B*j X + 1)
    gcongr

end GroupIntersective
