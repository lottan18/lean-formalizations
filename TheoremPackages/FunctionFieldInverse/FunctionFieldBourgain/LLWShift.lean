import FunctionFieldBourgain.LLWPsi
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! # Lê–Liu–Wooley (3.5)–(3.6)
The multiset of products is counted by a pair of sums. We retain the exact
cardinality of L throughout the averaging and Hölder steps. -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset
open scoped Classical
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ}
  [Fact p.Prime] [CharP F p] {r : ι → ℕ} {i : ι} {s t n M : ℕ}

theorem holder_one {I : Type*} (S : Finset I) (hS : S.Nonempty) (z : I → ℂ)
    {x : ℝ} (hx : 0 ≤ x) (h : S.card * x ≤ ‖∑ l ∈ S, z l‖) (m : ℕ) :
    S.card * x^m ≤ ∑ l ∈ S, ‖z l‖^m := by
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr hS
  have hj := (convexOn_pow (𝕜:=ℝ) m).map_sum_le (t:=S) (p:=fun l => ‖z l‖)
    (w:=fun _ => (S.card:ℝ)⁻¹) (fun _ _ => by positivity)
    (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc.ne'])
    (fun _ _ => norm_nonneg _)
  simp only [smul_eq_mul,← mul_sum] at hj
  rw [← le_inv_mul_iff₀ hc]
  exact (pow_le_pow_left₀ hx ((le_inv_mul_iff₀ hc).mpr
    (h.trans (norm_sum_le _ _))) m).trans hj

theorem shift_average (p : ℕ) [Fact p.Prime] [CharP F p] (r : ι → ℕ)
    (α : ι → Torus F) {S : Finset F[X]} (hM : M ≤ n)
    (hl : ∀ l ∈ S, Monic l ∧ l.natDegree = M) :
    (∑ x ∈ ball F n, character r α (-x) *
      ∑ l ∈ S, shiftedSum p r (n-M) (expand p r α 1 (-x)) l) =
      S.card * ((Fintype.card F:ℂ)^(n-M) * ∑ x ∈ ball F n, character r α x) := by
  have hmem (l) (h : l ∈ S) (w) (hw : w ∈ ball F (n-M)) (x) (hx : x ∈ ball F n) :
      l*w-x ∈ ball F n := by
    have he := (hl l h).2
    have hd := deg_reassemble (hl l h).1 (he.le.trans hM)
      (u:=w) (by rw [he]; exact mem_ball.mp hw) (b:=0) (by simp)
    rw [add_zero] at hd
    exact mem_ball.mpr ((degree_sub_le _ _).trans_lt (max_lt hd (mem_ball.mp hx)))
  conv_lhs => simp only [shiftedSum,mul_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro l h
  rw [sum_comm,← Nat.cast_pow,← card_ball,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro w hw
  refine sum_bij' (fun x _ => l*w-x) (fun x _ => l*w-x) (hmem l h w hw)
    (hmem l h w hw) (by simp) (by simp) ?_
  intro x _
  simpa only [character,one_mul,sub_eq_add_neg] using (phase_expand p r α 1 (-x) (l*w)).symm

theorem shift_lower (p : ℕ) [Fact p.Prime] [CharP F p] (r : ι → ℕ)
    (α : ι → Torus F) {S : Finset F[X]} (hM : M ≤ n)
    (hl : ∀ l ∈ S, Monic l ∧ l.natDegree = M) :
    ∃ x ∈ ball F n, S.card * ((Fintype.card F:ℝ)^(n-M) * ‖weyl r n α‖) ≤
      ‖∑ l ∈ S, shiftedSum p r (n-M) (expand p r α 1 (-x)) l‖ := by
  let z (x : F[X]) := ∑ l ∈ S, shiftedSum p r (n-M) (expand p r α 1 (-x)) l
  obtain ⟨x,hx,hm⟩ := exists_max_image (ball F n) (fun x => ‖z x‖) (ball_nonempty F n)
  refine ⟨x,hx,?_⟩
  have ht : ‖∑ y ∈ ball F n, character r α (-y) * z y‖ ≤
      ∑ _ ∈ ball F n, ‖z x‖ := (norm_sum_le _ _).trans (sum_le_sum fun y hy => by
    rw [norm_mul,character,phase_norm,one_mul]
    exact hm y hy)
  dsimp only [z] at ht
  rw [shift_average p r α hM hl,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,
    Complex.norm_natCast,sum_const,nsmul_eq_mul,card_ball,Nat.cast_pow] at ht
  rw [weyl,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,inv_pow]
  rw [← inv_mul_le_iff₀ (by positivity : (0:ℝ) < (Fintype.card F:ℝ)^n)] at ht
  unfold character at ht
  exact le_trans (le_of_eq (by ring)) ht

theorem shift_holder (hr' : Function.Injective r) (hr : ∀ j, 0 < r j)
    (hi : StarMax p r i) (α : ι → Torus F) {S : Finset F[X]} (hM : M ≤ n)
    (hl : ∀ l ∈ S, Monic l ∧ l.natDegree = M) (hS : S.Nonempty) (s : ℕ) :
    ∃ γ : ↥(shadow p r) → Torus F, γ (liftIndex p hr i) = α i ∧
      S.card * ((Fintype.card F:ℝ)^(n-M) * ‖weyl r n α‖)^(2*s) ≤
        ∑ l ∈ S, ‖shiftedSum p r (n-M) γ l‖^(2*s) := by
  obtain ⟨x,_,hx⟩ := shift_lower p r α hM hl
  refine ⟨expand p r α 1 (-x),?_,holder_one S hS _ (by positivity) hx _⟩
  rw [top_coefficient hr' hr hi]
  apply LinearMap.ext
  intro y
  simp only [multiplyFreq_apply,one_pow,one_mul]

end FunctionFieldBourgain.LLWProof
