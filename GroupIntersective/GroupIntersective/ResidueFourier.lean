import GroupIntersective.SparseCase

/-! Orthogonality over residue classes for (5.11), (5.12) and (12.6). -/
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace GroupIntersective

theorem e_nat (t : ℝ) (a : ℕ) : e (a*t) = (e t)^a := by
  rw [e,e,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul]

theorem character_sum {q : ℕ} [NeZero q] (k : ℤ) :
    ∑ a ∈ range q, e (a*((k:ℝ)/q)) = if (k:ZMod q) = 0 then (q:ℂ) else 0 := by
  have hq : 0 < q := NeZero.pos _
  simp_rw [e_nat]
  by_cases hk : (k:ZMod q) = 0
  · have h : e ((k:ℝ)/q) = 1 := by
      obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k q).mp hk
      rw [hz,Int.cast_mul,Int.cast_natCast,mul_div_cancel_left₀ _ (by positivity),e_int]
    simp [hk,h]
  have hn : e ((k:ℝ)/q) ≠ 1 := by
    intro h
    obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp h
    have he : (k:ℝ)/q = z := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast]
      exact mul_right_cancel₀ (mul_ne_zero
        (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero) hz
    apply hk
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨z,by exact_mod_cast (div_eq_iff (by positivity)).mp he |>.trans (mul_comm _ _)⟩
  rw [if_neg hk]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  rw [geom_sum_mul,← e_nat,mul_div_cancel₀ _ (by positivity),e_int,sub_self,zero_mul]

def residuePhase {q : ℕ} (b : ZMod q) (a : ℤ) := e (-(b.val:ℝ)*(a/q))

theorem residue_orthogonal {q : ℕ} [NeZero q] (b c : ZMod q) :
    ∑ a ∈ range q, residuePhase b a * conj (residuePhase c a) =
      if b = c then (q:ℂ) else 0 := by
  have hh (a : ℕ) : residuePhase b a * conj (residuePhase c a) =
      e (a*((↑((c.val:ℤ) - b.val):ℝ)/q)) := by
    rw [residuePhase,residuePhase,← e_neg,← e_add]
    congr 1; push_cast; ring
  rw [sum_congr rfl (fun a _ => hh a),character_sum]
  simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_zero,eq_comm]

theorem residue_parseval {q : ℕ} [NeZero q] (U : ZMod q → ℂ) :
    (∑ a ∈ range q, ‖∑ b, U b * residuePhase b a‖^2) = q * ∑ b, ‖U b‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.sq_norm,← Complex.mul_conj,map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  have hh (c : ZMod q) :
      (∑ a ∈ range q, U c * residuePhase c a * (conj (U b) * conj (residuePhase b a))) =
        U c * conj (U b) * (if c = b then (q:ℂ) else 0) := by
    rw [← residue_orthogonal,mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  simp only [hh,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  ring

def fiber (S : Finset ℤ) {q : ℕ} (b : ZMod q) := S.filter fun n : ℤ => (n:ZMod q) = b

theorem fiber_sum {R : Type} [AddCommMonoid R] (S : Finset ℤ)
    (q : ℕ) [NeZero q] (f : ℤ → R) :
    (∑ b : ZMod q, ∑ n ∈ fiber S b, f n) = ∑ n ∈ S, f n :=
  sum_fiberwise S (fun n => (n:ZMod q)) f

theorem fourier_fiber (S : Finset ℤ) (f : ℤ → ℂ) {q : ℕ} [NeZero q] (a : ℤ) (ξ : ℝ) :
    fourierSum S f (a/(q:ℝ)+ξ) =
      ∑ b : ZMod q, fourierSum (fiber S b) f ξ * residuePhase b a := by
  rw [fourierSum,← fiber_sum _ q]
  apply sum_congr rfl
  intro b _
  rw [fourierSum,sum_mul]
  apply sum_congr rfl
  intro n hn
  have hq : 0 < q := NeZero.pos _
  have he : n ≡ (b.val:ℤ) [ZMOD (q:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using (mem_filter.mp hn).2
  have hphase : e (-(n:ℝ)*(a/q)) = residuePhase b a := by
    have hp := character_congr hq (he.neg.mul_right a)
    simpa only [character,Int.cast_mul,Int.cast_neg,Int.cast_natCast,
      residuePhase,mul_div_assoc] using hp
  rw [mul_add,e_add,hphase,mul_right_comm (f n),mul_assoc]

theorem fourier_fiber_energy (S : Finset ℤ) (f : ℤ → ℂ) (q : ℕ) [NeZero q] (ξ : ℝ) :
    ∑ a ∈ range q, ‖fourierSum S f (a/(q:ℝ)+ξ)‖^2 =
      q * ∑ b : ZMod q, ‖fourierSum (fiber S b) f ξ‖^2 := by
  have he (a : ℕ) := fourier_fiber S f (q:=q) a ξ
  simp only [Int.cast_natCast] at he
  simp_rw [he]
  exact residue_parseval _

end GroupIntersective
