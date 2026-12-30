import FunctionFieldBourgain.LLWBounds

/-! # Parameters in Lê–Liu–Wooley (3.10)
Reserve half of the small loss for absorbing the polynomial prefactor.
Then the constant C₃ in (3.10) can be taken to be one. -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Filter
open scoped Topology
variable {q η δ A B : ℝ} {M k m s t W n D : ℕ}

theorem cancel_moment (hq : 1 < q) (hA : 0 < A) (hδ : 0 < δ)
    (hM : 0 < M) (hD : D ≤ k*M) (hm : (m:ℝ) ≤ A*q^(δ*D))
    {y : ℝ} (hy : 0 ≤ y) (hJ : y ≤ B * q^(((2*s:ℕ) - (W:ℝ) + δ)*t))
    (h : q^M / (2*M) * (q^t * q^(-η))^(2*s) ≤ m * (q^(W*t) * y)) :
    q^((M:ℝ)-(2*s:ℕ)*η) ≤ 2*M*A*B * q^(δ*((k:ℝ)*M+t)) := by
  have hq' := zero_lt_one.trans hq
  have hk : (m:ℝ) ≤ A*q^(δ*((k:ℝ)*M)) := hm.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq.le (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hD) hδ.le)) hA.le)
  have ht := h.trans (mul_le_mul hk (mul_le_mul_of_nonneg_left hJ (by positivity))
    (by positivity) (by positivity))
  rw [div_mul_eq_mul_div,(div_le_iff₀ (by positivity : (0:ℝ) < 2*M))] at ht
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < q^((2*s:ℕ)*(t:ℝ)))).mp
  calc
    _ = q^M * (q^t * q^(-η))^(2*s) := by
      rw [← Real.rpow_add hq',← Real.rpow_natCast q M,← Real.rpow_natCast q t,
        ← Real.rpow_add hq',← Real.rpow_mul_natCast hq'.le,← Real.rpow_add hq']
      congr 1
      ring
    _ ≤ _ := ht
    _ = _ := by
      rw [← Real.rpow_natCast q (W*t),Nat.cast_mul]
      calc
        _ = 2*M*A*B * (q^(δ*((k:ℝ)*M)) *
            (q^((W:ℝ)*t) * q^(((2*s:ℕ)-(W:ℝ)+δ)*t))) := by ring
        _ = _ := by
          rw [← Real.rpow_add hq',← Real.rpow_add hq',mul_assoc (2*M*A*B),
            ← Real.rpow_add hq']
          congr 2
          ring

theorem absorb_factor (hq : 1 < q) (hA : 0 < A) (hB : 0 < B) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 2*n*A*B < q^(δ*n) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 (Real.one_lt_rpow hq hδ)
  filter_upwards [ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(2*A*B)))]
    with n hn
  rw [pow_one,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at hn
  rw [Real.rpow_mul_natCast (zero_le_one.trans hq.le)]
  linarith

theorem incompatible (hq : 1 < q) (hA : 0 < A) (hB : 0 < B)
    (hδ : 0 < δ) (hk : 0 < k) (hM : M ≤ n) (ht : t = n-M)
    (hf : 2*n*A*B < q^((k:ℝ)*δ*n))
    (h : q^((M:ℝ)-(2*s:ℕ)*η) ≤ 2*M*A*B * q^(δ*((k:ℝ)*M+t)))
    (hlo : 2*k*δ*n + (2*s:ℕ)*η < (M:ℝ)) : False := by
  have hq' := zero_lt_one.trans hq
  have hM' : (M:ℝ) ≤ n := by exact_mod_cast hM
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hts : (t:ℝ) = n-(M:ℝ) := by rw [ht,Nat.cast_sub hM]
  have he : 2*M*A*B < q^((k:ℝ)*δ*n) := lt_of_le_of_lt (by gcongr) hf
  have hun : (k:ℝ)*M+t ≤ k*(n:ℝ) := by nlinarith
  have he' := mul_le_mul_of_nonneg_left hun hδ.le
  have hh := h.trans_lt (mul_lt_mul_of_pos_right he (by positivity))
  rw [← Real.rpow_add hq'] at hh
  exact (not_le_of_gt hh) (Real.rpow_le_rpow_of_exponent_le hq.le (by linarith))

theorem parameter_choice (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 2*k*δ ≤ 1/8 ∧ 2*k*δ ≤ ε/2 := by
  refine ⟨min (1/8) (ε/2) / (2*k),by positivity,?_⟩
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*k ≠ 0)]
  exact ⟨min_le_left _ _,min_le_right _ _⟩

/-- Choice (3.10) with the losses as above. -/
theorem parameter_scale (hδ : 0 < δ) (hk : 0 < k) (hs : 0 < s)
    {ε : ℝ} (hε : 0 < ε) (hsmall : 2*k*δ ≤ 1/8) (heps : 2*k*δ ≤ ε/2)
    (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, 0 ≤ η → η ≤ 1/(8*s)*n →
      ∃ M : ℕ, 0 < M ∧ D ≤ M ∧ 2*M ≤ n ∧
        2*k*δ*n + (2*s:ℕ)*η < (M:ℝ) ∧ (M:ℝ) ≤ ε*n + (2*s:ℕ)*η := by
  have h₀ := Tendsto.const_mul_atTop (by positivity : 0 < 2*(k:ℝ)*δ)
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₁ := Tendsto.const_mul_atTop (by positivity : 0 < ε/2)
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h₀.eventually (eventually_ge_atTop (D:ℝ)),
    h₁.eventually (eventually_ge_atTop 1),eventually_ge_atTop 8] with n h₀n h₁n hn
  intro η hη hη'
  let x := 2*k*δ*n + (2*s:ℕ)*η
  let M := ⌊x+1⌋₊
  have hlo : x < M := by linarith [Nat.lt_floor_add_one (x+1)]
  have hup : (M:ℝ) ≤ x+1 := Nat.floor_le (by dsimp [x]; positivity)
  have hη₀ : 0 ≤ ((2*s:ℕ):ℝ)*η := by positivity
  have hη₁ : ((2*s:ℕ):ℝ)*η ≤ n/4 := by
    have hu := mul_le_mul_of_nonneg_left hη' (by positivity : 0 ≤ ((2*s:ℕ):ℝ))
    refine hu.trans_eq ?_
    push_cast
    field_simp
    ring
  have hδ' := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) n)
  have heps' := mul_le_mul_of_nonneg_right heps (Nat.cast_nonneg (α:=ℝ) n)
  have hnh : (8:ℝ) ≤ n := by exact_mod_cast hn
  dsimp only [x] at hup hlo
  refine ⟨M,Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hlo),?_,?_,hlo,?_⟩
  · exact_mod_cast (show (D:ℝ) ≤ M by linarith)
  · exact_mod_cast (show 2*(M:ℝ) ≤ n by linarith)
  · linarith

end FunctionFieldBourgain.LLWProof
