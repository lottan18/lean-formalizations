import GroupIntersective.Budget

/-! Section 5. Inductively pass down the progression supplied by
Proposition 5.1 and propagate the strict inequality (5.4). -/
noncomputable section
open Real Polynomial Finset Filter
namespace GroupIntersective

/-- The data carried from one iteration to the next. -/
structure Stage {h : ℤ[X]} (hi : IsIntersective h) (K : Constants)
    (ε c U a : ℝ) (i : ℕ) where
  X : ℝ
  ℓ : ℕ
  A : Finset ℤ
  hx : 0 < X
  hl : 0 < ℓ
  hA : A ⊆ box X
  avoid : Avoids (auxiliary hi ℓ) ↑A
  x_upper : log X ≤ U
  large : exp (-c * F ε X) < density A X
  steps : log a + K.gain * i ≤ log (density A X)
  shrink : U - log X ≤ Start.budget K U a (density A X)
  modulus : log ℓ ≤ Start.budget K U a (density A X)

variable {h : ℤ[X]} {hi : IsIntersective h} {K : Constants} {ε c U a : ℝ}

/-- Since λ(q)(n−1) < X and q ≤ λ(q), the next product of moduli
grows by at most 2X/n. -/
theorem log_progression_bound {X : ℝ} {x : ℤ} {q n : ℕ} (hq : 0 < q)
    (hn : 0 < n) (hX : 0 < X) (hp : Progression X x (scale hi q) n)
    (hlarge : 1 ≤ log n) :
    log q ≤ log 2 + log X - log n := by
  have h2 : (2:ℝ) ≤ n := by
    rw [← log_le_log_iff (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs : (q:ℝ) ≤ scale hi q := by exact_mod_cast le_scale hi hq
  have hc : (q:ℝ)*n ≤ 2*X := by
    have hh := progression_span hn hp
    nlinarith [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 2*(n-1:ℝ) by linarith)
      (show (0:ℝ) ≤ q by positivity),mul_le_mul_of_nonneg_right hs
        (show (0:ℝ) ≤ n-1 by linarith)]
  rw [le_sub_iff_add_le,← log_mul (by positivity) (by positivity),
    ← log_mul (by norm_num) hX.ne']
  exact log_le_log (by positivity) hc

theorem advance (H : Start K ε c U a) (hs : Scheme hi ε K)
    (hU : K.C ≤ exp (U/2))
    (cap : ∀ X : ℝ, exp (U/2) ≤ X → ∀ ℓ : ℕ, 0 < ℓ →
      (ℓ:ℝ) ≤ exp ((log X)^modulusExponent ε) →
      ∀ A : Finset ℤ, A ⊆ box X → Avoids (auxiliary hi ℓ) ↑A → density A X ≤ 2/3)
    {i : ℕ} (S : Stage hi K ε c U a i) : Nonempty (Stage hi K ε c U a (i+1)) := by
  let α := density S.A S.X
  have ha : 0 < α := (exp_pos _).trans S.large
  have hu : α ≤ 1 := density_le_one S.hx S.hA
  obtain ⟨hx,hbnd⟩ := H.window ha hu S.shrink
  have hX : exp (U/2) ≤ S.X := (le_log_iff_exp_le S.hx).mp hx
  have hℓ := (log_le_iff_le_exp (by exact_mod_cast S.hl : (0:ℝ) < S.ℓ)).mp
    (S.modulus.trans hbnd)
  have hcap : α ≤ 2/3 := cap _ hX _ S.hl hℓ _ S.hA S.avoid
  have hlog : 1 ≤ log S.X := by linarith [H.hu]
  have hl : exp (-K.c * F ε S.X) < α := by
    have hf : 0 ≤ F ε S.X := rpow_nonneg (by linarith) _
    exact lt_of_le_of_lt (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg H.hc') hf)) S.large
  rcases hs _ _ _ (hU.trans hX) S.hl hℓ S.hA S.avoid ha hcap with
    ⟨_,hsmall⟩ | ⟨q,n,x,hq,hn,hP,hinc⟩
  · exact (hl.not_ge hsmall).elim
  let B := pullback S.A x (scale hi q) n
  let β := density B (n:ℝ)
  have hB : B ⊆ box (n:ℝ) := by
    intro y hy
    simpa [box] using (mem_filter.mp hy).1
  have hfree : Avoids (auxiliary hi (q*S.ℓ)) ↑B :=
    proposition_4_1 hi S.hl hq S.avoid (fun _ hy => (mem_filter.mp hy).2)
  have hn' : 0 < (n:ℝ) := by positivity
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hyn := progression_le hn (scale_pos hi q) hP
  have hb : 0 < β := hinc.positive ha
  have hb' : β ≤ 1 := density_le_one hn' hB
  have hl' : exp (-c * F ε n) < β := by
    exact lt_of_not_ge (fun hbad => S.large.not_ge
      (step_back H.he H.hc H.hcost S.hx hlog hn1 hyn ha hu hb hl hinc hbad))
  obtain ⟨hgain,hlen⟩ := H.add_loss S.hx hn' hlog S.x_upper ha hu hl hinc
  have hs' : U - log n ≤ Start.budget K U a β := by
    have h2 : 0 < log 2 := log_pos (by norm_num)
    linarith only [hlen,S.shrink,h2]
  have hlarge := (H.window hb hb' hs').1
  have hq' := log_progression_bound hq hn S.hx hP (by linarith [H.hu])
  refine ⟨⟨n,q*S.ℓ,B,hn',mul_pos hq S.hl,hB,hfree,
    (log_le_log hn' hyn).trans S.x_upper,hl',?_,hs',?_⟩⟩
  · rw [Nat.cast_add,Nat.cast_one]
    linarith only [S.steps,hgain]
  · rw [Nat.cast_mul,log_mul (by positivity) (by exact_mod_cast S.hl.ne')]
    linarith only [S.modulus,hlen,hq']

end GroupIntersective
