import GroupIntersective.Endpoint

/-! The large partial sum and the admissibility conditions for
applying Lemma 8.2 to its phase. -/
noncomputable section
open Real Filter Polynomial GroupIntersective.Sieve
namespace GroupIntersective

theorem large_partial {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree)
    (hs : PositiveShape h) {w : ℝ → ℝ} (hw : SmoothWeight w) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ (ℓ : ℕ) (X Y U θ δ : ℝ), 0 < ℓ → 2 ≤ Y → 0 < δ →
      let f := auxiliary hi ℓ
      let r := δ/(C*J f U)
      evalR f Y = X → δ*X ≤ ‖weightHat w f U X Y θ‖ →
      ∃ ξ N : ℝ, |ξ| ≤ B * J f U / δ ∧ r*Y ≤ N ∧ N ≤ Y ∧
        r*N ≤ ‖weylSum f U N (-θ+ξ/X)‖ := by
  let k := (h.natDegree:ℝ)
  have hk0 : 0 < k := by unfold k; exact_mod_cast (show 0 < h.natDegree by omega)
  have ha := firstMass_pos w
  have hb := firstMoment_pos w
  let C := 128*firstMass w*k^2
  let B := 32*k^2*firstMoment w
  refine ⟨C,B,by unfold C; positivity,by unfold B; positivity,?_⟩
  intro ℓ X Y U θ δ hℓ hY hδ f r he hlarge
  have hJ := J_pos (show 2 ≤ f.natDegree by unfold f; rwa [auxiliary_degree hi hℓ]) U
  obtain ⟨ξ,hξ,hp⟩ := equation_8_13 hi hs hk hw hℓ hY hδ he hlarge
  let R := δ/(2*J f U)/(4*firstMass w)
  have hR : 0 < R := by unfold R; positivity
  have hr : R / (16*k^2) = r := by
    unfold R r C
    field_simp
    ring
  have hbig : R*evalR f Y ≤ ‖phaseSum f U Y (-θ+ξ/X) (Dweight f)‖ := by
    rw [he]
    exact le_trans (by unfold R; exact le_of_eq (by ring)) hp
  obtain ⟨N,hN,hle,hbnd⟩ := equation_8_15 hi hs hℓ hY hR hbig
  refine ⟨ξ,N,hξ.trans_eq ?_,?_⟩
  · change 4*(4*k^2)*firstMoment w/(δ/(2*J f U)) = B * J f U / δ
    unfold B
    field_simp
    ring
  · rw [← hr]
    exact ⟨hN,hle,hbnd⟩

theorem threshold_lower {E X ε r : ℝ} {k : ℕ} (he : 0 < ε) (hX : 1 ≤ log X)
    (hE : 1 ≤ E) (h : 4*E*(logWeight k X * exp (-F ε X)) ≤ r) :
    1 ≤ r * weylCutoff ε X := by
  let Z := weylCutoff ε X
  have hz : 0 < Z := exp_pos _
  have hl : 1 ≤ logWeight k X := one_le_rpow hX (by positivity)
  have ht : 1 ≤ exp (-F ε X) * Z := by
    unfold Z weylCutoff F
    rw [← exp_add,one_le_exp_iff,modulusExponent_eq he]
    rw [neg_add_eq_sub]
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le hX (by linarith))
  apply le_trans _ (mul_le_mul_of_nonneg_right h hz.le)
  rw [mul_assoc,mul_assoc (logWeight k X)]
  exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_mul_of_one_le_of_one_le hl ht)

theorem lower_N {k : ℕ} (hk : 2 ≤ k) {X Y N Z r b : ℝ}
    (hX : 1 < X) (hY : 0 < Y) (hN : 0 < N) (hz : 0 < Z) (hb : 0 < b)
    (hl : X ≤ b*(2*Y)^k) (hr : 1 ≤ r*Z) (hn : r*Y ≤ N)
    (hsmall : b*(2*Z)^k ≤ X^((1:ℝ)/2)) :
    X^((1:ℝ)/2/k) ≤ N := by
  have hx : 0 < X := by linarith
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hy : Y ≤ Z*N := calc
    _ ≤ r*Z*Y := le_mul_of_one_le_left hY.le hr
    _ = Z*(r*Y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn hz.le
  have hu : X ≤ X^((1:ℝ)/2)*N^k := calc
    _ ≤ b*(2*Y)^k := hl
    _ ≤ b*(2*(Z*N))^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hb.le
    _ = b*(2*Z)^k*N^k := by rw [← mul_assoc,mul_pow,← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  apply le_of_pow_le_pow_left₀ (show k ≠ 0 by omega) hN.le
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < X^((1:ℝ)/2))
  rw [← Real.rpow_add hx, show (1:ℝ)/2 + (1/2/k) * k = 1 by rw [div_mul_cancel₀ _ hk0]; norm_num,Real.rpow_one]
  exact hu

theorem threshold_upper {k : ℕ} {X ε b E N r : ℝ}
    (hX : 1 ≤ log X) (hN : 0 < N) (hE : 1 ≤ E) (hT : 1 ≤ weylT k X b N)
    (h : 4*E*(logWeight k X * exp (-F ε X)) ≤ r)
    (ht : (4*E*weylT k X b N*weylCutoff ε X)^(2^k:ℕ)*weylCutoff ε X ≤ N)
    (he : 0 < ε) :
    weylThreshold k E X b N ε ≤ r := by
  let K : ℕ := 2^k
  let Z := weylCutoff ε X
  let T := weylT k X b N
  have hK : 0 < K := by unfold K; positivity
  have hz : 0 < Z := exp_pos _
  have ht0 : 0 < T := by unfold T; linarith
  have hr := threshold_lower he hX hE h
  have hl : (4*E*T*Z)*(Z/N)^(((2:ℝ)^k)⁻¹) ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hK.ne' zero_le_one
    rw [one_pow,mul_pow,← show (K:ℝ) = (2:ℝ)^k by simp [K],
      Real.rpow_inv_natCast_pow (by positivity) hK.ne',← mul_div_assoc,div_le_iff₀ hN,one_mul]
    exact ht
  have hu : 4*E*T*(Z/N)^(((2:ℝ)^k)⁻¹) ≤ r := by
    apply le_of_mul_le_mul_right _ hz
    rw [mul_right_comm]
    exact hl.trans hr
  change 2*E * (logWeight k X * exp (-F ε X) + T*(Z/N)^(((2:ℝ)^k)⁻¹)) ≤ r
  linarith

end GroupIntersective
