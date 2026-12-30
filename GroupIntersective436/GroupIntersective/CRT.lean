import GroupIntersective.Split

/-! Equations (7.6)–(7.8). The restricted complete sum factors
by the ordinary Chinese remainder theorem. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace GroupIntersective

def e (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * (2 * Real.pi * Complex.I))

theorem e_norm (t : ℝ) : ‖e t‖ = 1 := by
  rw [e,← mul_assoc,← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _

theorem e_add (s t : ℝ) : e (s+t) = e s * e t := by
  simp only [e,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem e_int (z : ℤ) : e z = 1 := by
  simpa only [e,Complex.ofReal_intCast] using Complex.exp_int_mul_two_pi_mul_I z

def character (q : ℕ) (x : ℤ) := e ((x:ℝ) / q)

theorem character_congr {q : ℕ} (hq : 0 < q) {a b : ℤ} (h : a ≡ b [ZMOD (q:ℤ)]) :
    character q a = character q b := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  have he : (b:ℝ) = a + q * (k:ℝ) := by
    exact_mod_cast (show b = a + (q:ℤ)*k by linarith)
  rw [character,character,he,add_div,mul_div_cancel_left₀ _ (by positivity),e_add,e_int,mul_one]

theorem eval_congr (f : ℤ[X]) {q : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (q:ℤ)]) :
    f.eval a ≡ f.eval b [ZMOD (q:ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  have he (t : ℤ) : ((f.eval t:ℤ):ZMod q) =
      (f.map (Int.castRingHom (ZMod q))).eval (t:ZMod q) := by
    rw [eval_map]
    exact (eval₂_at_apply (p:=f) (Int.castRingHom (ZMod q)) t).symm
  rw [he,he,(ZMod.intCast_eq_intCast_iff a b q).mpr h]

variable {m n : ℕ}

theorem equation_7_6 (hmn : m.Coprime n) (f : ℤ[X]) (U : ℝ) (s : ℤ) :
    Wq f U (m*n) s ↔ Wq f U m s ∧ Wq f U n s := by
  constructor
  · intro hw
    exact ⟨fun p hp hd => hw p hp (dvd_mul_of_dvd_left hd n),
      fun p hp hd => hw p hp (dvd_mul_of_dvd_right hd m)⟩
  · rintro ⟨hm,hn⟩ p hp hd
    have hpr := (mem_smallPrimes.mp hp).1
    by_cases ht : p ∣ m
    · exact hm p hp (((hmn.of_dvd_left ht).pow_left _).dvd_of_dvd_mul_right hd)
    · exact hn p hp (((hpr.coprime_iff_not_dvd.mpr ht).pow_left _).dvd_of_dvd_mul_left hd)

theorem equation_7_7 (hm : 0 < m) (hn : 0 < n) {u v : ℤ}
    (huv : u * (m:ℤ) + v * (n:ℤ) = 1) (x : ℤ) :
    character (m*n) x = character m (v*x) * character n (u*x) := by
  have h1 : (u:ℝ) * m + v * n = 1 := by exact_mod_cast huv
  simp only [character,← e_add,Nat.cast_mul,Int.cast_mul]
  congr 1
  field_simp
  linear_combination -(x:ℝ) * h1

def residueTerm (f : ℤ[X]) (U : ℝ) (a : ℤ) (q : ℕ) (s : ZMod q) : ℂ :=
  if Wq f U q (s.val:ℤ) then character q (a * f.eval (s.val:ℤ)) else 0

def completeSum (f : ℤ[X]) (U : ℝ) (a : ℤ) (q : ℕ) : ℂ :=
  if h : q ≠ 0 then
    let : NeZero q := ⟨h⟩
    ∑ s : ZMod q, residueTerm f U a q s
  else 0

theorem completeSum_eq (f : ℤ[X]) (U : ℝ) (a : ℤ) (q : ℕ) [NeZero q] :
    completeSum f U a q = ∑ s : ZMod q, residueTerm f U a q s := by
  rw [completeSum,dif_pos (NeZero.ne q)]

private theorem crt_residue (hmn : m.Coprime n) [NeZero m] [NeZero n] (s : ZMod (m*n)) :
    let z := ZMod.chineseRemainder hmn s
    (s.val:ℤ) ≡ (z.1.val:ℤ) [ZMOD (m:ℤ)] ∧
    (s.val:ℤ) ≡ (z.2.val:ℤ) [ZMOD (n:ℤ)] := by
  have he : ZMod.chineseRemainder hmn s = ((s.val:ZMod m),(s.val:ZMod n)) := by
    trans (s.val:ZMod m × ZMod n)
    · simpa only [ZMod.natCast_zmod_val] using (map_natCast (ZMod.chineseRemainder hmn) s.val)
    · exact Prod.ext (map_natCast (RingHom.fst (ZMod m) (ZMod n)) s.val)
        (map_natCast (RingHom.snd (ZMod m) (ZMod n)) s.val)
  dsimp only
  rw [← ZMod.intCast_eq_intCast_iff,← ZMod.intCast_eq_intCast_iff]
  simp [he]

theorem completeSum_mul (hmn : m.Coprime n) (hm : 0 < m) (hn : 0 < n)
    {u v : ℤ} (huv : u * (m:ℤ) + v * (n:ℤ) = 1) (f : ℤ[X]) (U : ℝ) (a : ℤ) :
    completeSum f U a (m*n) =
      completeSum f U (v*a) m * completeSum f U (u*a) n := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  rw [completeSum_eq,completeSum_eq,completeSum_eq]
  let G := fun z : ZMod m × ZMod n =>
    residueTerm f U (v*a) m z.1 * residueTerm f U (u*a) n z.2
  trans ∑ z, G z
  · apply Fintype.sum_equiv (ZMod.chineseRemainder hmn).toEquiv
    intro s
    obtain ⟨hc,hd⟩ := crt_residue hmn s
    dsimp only [G,residueTerm,RingEquiv.toEquiv_eq_coe,RingEquiv.coe_toEquiv]
    rw [equation_7_6 hmn,(Wq_congr hc),(Wq_congr hd),equation_7_7 hm hn huv,
      ← mul_assoc,← mul_assoc,
      character_congr hm ((eval_congr f hc).mul_left (v*a)),
      character_congr hn ((eval_congr f hd).mul_left (u*a))]
    split_ifs <;> simp_all only [not_true_eq_false,and_false,
      and_true,mul_zero,zero_mul,not_false_eq_true]
  · rw [Fintype.sum_prod_type,sum_mul]
    simp only [G,mul_sum]

theorem completeSum_trivial (f : ℤ[X]) (U : ℝ) (a : ℤ) {m : ℕ} (hm : 0 < m) :
    ‖completeSum f U a m‖ ≤ (m:ℝ) := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [completeSum_eq]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ : ZMod m, (1:ℝ))
  · apply sum_le_sum
    intro s _
    unfold residueTerm
    split
    · rw [character,e_norm]
    · simp
  · simp [ZMod.card]

theorem equation_7_8 (hmn : m.Coprime n) (hm : 0 < m) (hn : 0 < n)
    (f : ℤ[X]) (U : ℝ) (a : ℤ) (ha : IsCoprime a (n:ℤ)) :
    ∃ b : ℤ, IsCoprime b (n:ℤ) ∧
      ‖completeSum f U a (m*n)‖ ≤ (m:ℝ) * ‖completeSum f U b n‖ := by
  obtain ⟨u,v,huv⟩ := hmn.isCoprime
  have hu : IsCoprime u (n:ℤ) := ⟨m,v,by rw [mul_comm (m:ℤ)]; exact huv⟩
  refine ⟨u*a,hu.mul_left ha,?_⟩
  rw [completeSum_mul hmn hm hn huv,norm_mul]
  exact mul_le_mul_of_nonneg_right (completeSum_trivial _ _ _ hm) (norm_nonneg _)

end GroupIntersective
