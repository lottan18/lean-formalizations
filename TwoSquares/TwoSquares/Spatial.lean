import TwoSquares.Dilation

noncomputable section
namespace TwoSquares.Paper
open Real Finset Local MajorArc Profile Poisson.GaussAlgebra

theorem A_norm (r : ℚ) (p : ℕ × ℕ) : ‖A r p‖ ≤ 1 := by
  have : NeZero r.den := ⟨r.den_nz⟩
  rw [A,arith,G_char,norm_div,Complex.norm_natCast]
  exact (div_le_one (by exact_mod_cast r.pos : 0 < (r.den:ℝ))).mpr
    (quadraticSum_norm_le _)

theorem C_norm (r : ℚ) : ‖C r.den (numerator r)‖ ≤ 1 := by
  have hh := (norm_sum_le (box r.den) (A r)).trans (sum_le_sum fun p _ => A_norm r p)
  rw [A_sum, norm_mul, norm_pow, Complex.norm_natCast] at hh
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  apply le_of_mul_le_mul_left _ (pow_pos hd 2)
  exact hh.trans_eq (by simp [box,sq])

def mix (u : Profile) (r : ℚ) (H t : ℝ) :=
  ∑ p ∈ grid H ×ˢ grid H, A r p * point u t (p.1/H) (p.2/H)

theorem split_grid {H : ℝ} {q : ℕ} (hq : 0 < q) (f : ℕ → ℂ) :
    ∑ x ∈ grid H, f x = ∑ s ∈ range q, ∑ x ∈ cell H q s, f x :=
  (sum_fiberwise_of_maps_to (g:=fun x => x%q) (fun x _ => mem_range.mpr (Nat.mod_lt x hq)) f).symm

theorem mix_eq (u : Profile) (r : ℚ) (H t : ℝ) :
    mix u r H t = ∑ p ∈ box r.den, A r p * cellSum u H t r.den p.1 p.2 := by
  rw [mix,box,sum_product,sum_product,split_grid r.pos]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm,split_grid r.pos]
  refine sum_congr rfl fun w _ => ?_
  rw [cellSum,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  dsimp only at hx' hy' ⊢
  have he := A_periodic r (x/r.den) (y/r.den) s w
  rw [← hx',← hy',Nat.div_add_mod,Nat.div_add_mod,hx',hy'] at he
  rw [he]

def planeCost (u : Profile) (L : ℝ) := (2*mass u + L)*L

theorem mix_error {u : Profile} {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (hb : LineBound u n L)
    {H : ℝ} (hH : 0 < H) {r : ℚ} (hsm : (r.den:ℝ) ≤ H) (t : ℝ) :
    ‖mix u r H t - (H:ℂ)^2 * C r.den (numerator r) * plane u t‖ ≤
      H^2 * planeCost u L * step r.den H t^n := by
  let d := (r.den:ℝ) / H
  let E := (2*mass u+L) * (L * step r.den H t ^ n)
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  have hde : (r.den:ℂ)^2 = (d:ℂ)^2 * (H:ℂ)^2 := by
    have h0 := Complex.ofReal_ne_zero.mpr hH.ne'
    dsimp [d]
    push_cast
    field_simp
  have hs : ‖(d:ℂ)^2 * mix u r H t - (∑ p ∈ box r.den, A r p) * plane u t‖ ≤
      (r.den:ℝ)^2 * E := by
    rw [mix_eq,mul_sum,sum_mul,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    have he (p) (hp : p ∈ box r.den) :
        ‖(d:ℂ)^2 * (A r p * cellSum u H t r.den p.1 p.2) - A r p * plane u t‖ ≤ E := by
      obtain ⟨hs,hr⟩ := mem_product.mp hp
      rw [mul_left_comm, ← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (A_norm r p)).trans
        (plane_estimate hL hb hH (mem_range.mp hs) (mem_range.mp hr) hsm t)
    exact (sum_le_sum he).trans_eq (by simp [box,sq])
  rw [A_sum,hde,mul_assoc ((d:ℂ)^2), mul_assoc ((d:ℂ)^2),
    ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hd hH)] at hs
  apply le_of_mul_le_mul_left _ (pow_pos (div_pos hd hH) 2)
  exact hs.trans_eq (by unfold E planeCost; field_simp)

end TwoSquares.Paper
