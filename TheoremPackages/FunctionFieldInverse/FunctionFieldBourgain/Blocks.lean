import FunctionFieldBourgain.Shadow

/-! Appendix B and Appendix C. Splitting the complete sum into blocks
and retaining a block at least as large as the original normalized sum. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ} [Fact p.Prime]
  {r : ι → ℕ}

def av (n : ℕ) (f : F[X] → ℂ) := (Fintype.card F:ℂ)⁻¹^n * ∑ x ∈ ball F n, f x

def character (r : ι → ℕ) (α : ι → Torus F) (x : F[X]) := phase α (momentCurve r x)

theorem av_unit {n : ℕ} {c : ℂ} (hc : ‖c‖ = 1) {f g : F[X] → ℂ}
    (he : ∀ x ∈ ball F n, f x = c * g x) : ‖av n f‖ₑ = ‖av n g‖ₑ := by
  rw [av,sum_congr rfl he,← mul_sum,mul_left_comm,enorm_mul,← ofReal_norm c,hc,
    ENNReal.ofReal_one,one_mul]
  rfl

theorem pigeon (n m : ℕ) (f : F[X] → F[X] → ℂ) :
    ∃ y ∈ ball F n, ‖av n (fun y => av m (f y))‖ₑ ≤ ‖av m (f y)‖ₑ := by
  obtain ⟨y,hy,hh⟩ := exists_max_image (ball F n) (fun y => ‖av m (f y)‖) (ball_nonempty F n)
  refine ⟨y,hy,?_⟩
  rw [← ofReal_norm,← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  unfold av
  rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  apply le_trans (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hh))
    (by positivity))
  rw [sum_const,nsmul_eq_mul,card_ball,Nat.cast_pow,← mul_assoc,inv_pow,
    inv_mul_cancel₀ (by positivity),one_mul]
  exact le_refl _

theorem av_foliate {g : F[X]} (hg : g.Monic) {n : ℕ} (hn : g.natDegree ≤ n)
    (f : F[X] → ℂ) :
    av n f = av g.natDegree (fun z => av (n-g.natDegree) (fun y => f (g*y+z))) := by
  unfold av
  rw [foliate hg hn,← mul_sum,← mul_assoc,← pow_add,Nat.add_sub_of_le hn]

theorem big_block {g : F[X]} (hg : g.Monic) {n : ℕ} (hn : g.natDegree ≤ n)
    (f : F[X] → ℂ) :
    ∃ z ∈ ball F g.natDegree, ‖av n f‖ₑ ≤ ‖av (n-g.natDegree) (fun y => f (g*y+z))‖ₑ := by
  rw [av_foliate hg hn]
  exact pigeon _ _ (fun z y => f (g*y+z))

theorem big_residue {g : F[X]} (hg : g.Monic) {n : ℕ} (hn : g.natDegree ≤ n)
    (f : F[X] → ℂ) :
    ∃ y ∈ ball F (n-g.natDegree), ‖av n f‖ₑ ≤ ‖av g.natDegree (fun z => f (g*y+z))‖ₑ := by
  have he : av n f = av (n-g.natDegree) (fun y => av g.natDegree (fun z => f (g*y+z))) := by
    unfold av
    rw [foliate hg hn,sum_comm,← mul_sum,← mul_assoc,← pow_add,Nat.sub_add_cancel hn]
  rw [he]
  exact pigeon _ _ (fun y z => f (g*y+z))

theorem big_progression {g : F[X]} (hg : g.Monic) {n M : ℕ} (hn : g.natDegree + M ≤ n)
    (f : F[X] → ℂ) :
    ∃ s ∈ ball F n, ‖av n f‖ₑ ≤ ‖av M (fun y => f (g*y+s))‖ₑ := by
  obtain ⟨z,hz,h₁⟩ := big_block hg (by omega : g.natDegree ≤ n) f
  have hm := monic_X_pow (R:=F) M
  have hd : (X^M : F[X]).natDegree ≤ n - g.natDegree := by rw [natDegree_X_pow]; omega
  obtain ⟨u,hu,h₂⟩ := big_residue hm hd (fun y => f (g*y+z))
  have hs := deg_reassemble hm hd (mem_ball.mp hu) (b:=0) (by simp)
  rw [add_zero] at hs
  refine ⟨g*(X^M*u)+z,mem_ball.mpr (deg_reassemble hg (by omega) hs (mem_ball.mp hz)),?_⟩
  rw [natDegree_X_pow] at h₂
  have he (y) : g*(X^M*u+y)+z = g*y+(g*(X^M*u)+z) := by ring
  simp_rw [he] at h₂
  exact h₁.trans h₂

theorem av_expand (p : ℕ) [Fact p.Prime] [CharP F p] (r : ι → ℕ)
    (α : ι → Torus F) (g z : F[X]) (n : ℕ) :
    ‖av n (fun y => character r α (g*y+z))‖ₑ =
    ‖weyl (shadowMap p r) n (expand p r α g z)‖ₑ :=
  av_unit (phase_norm α (momentCurve r z)) (g:=character (shadowMap p r) (expand p r α g z))
    (fun y _ => phase_expand p r α g z y)

theorem linear_vanish (hi : Injective r) (hr : ∀ i, 0 < r i) {i : ι}
    (h : StarMax p r i) (he : r i = 1) (α : ι → Torus F) {n : ℕ}
    (hn : ¬ Close n (α i)) : weyl r n α = 0 := by
  have hi' (j) : j = i := hi ((h.linear hr he j).trans he.symm)
  have hs (y : F[X]) : phase α (momentCurve r y) = traceCharacter F (α i y) := by
    rw [phase,dotResidue,sum_eq_single i]
    · simp [momentCurve,he]
    · intro j _ hj; exact (hj (hi' j)).elim
    · simp
  unfold Close at hn
  push Not at hn
  obtain ⟨x,hx,hx'⟩ := hn
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp (traceCharacter_ne_one F)
  let z := (a / α i x) • x
  have hz : z ∈ ball F n := mem_ball.mpr ((degree_smul_le _ _).trans_lt (mem_ball.mp hx))
  let S := ∑ y ∈ ball F n, traceCharacter F (α i y)
  have hh : traceCharacter F a * S = S := by
    unfold S
    rw [mul_sum]
    apply sum_nbij' (z+·) (·-z)
    · exact fun _ hy => mem_ball.mpr ((degree_add_le _ _).trans_lt
        (max_lt (mem_ball.mp hz) (mem_ball.mp hy)))
    · exact fun _ hy => mem_ball.mpr ((degree_sub_le _ _).trans_lt
        (max_lt (mem_ball.mp hy) (mem_ball.mp hz)))
    · intro y _; abel
    · intro y _; abel
    · intro y _
      rw [map_add,AddChar.map_add_eq_mul]
      simp [z,div_mul_cancel₀ _ hx']
  have h₀ : S = 0 := by
    by_contra hh'
    exact ha (mul_right_cancel₀ hh' (hh.trans (one_mul S).symm))
  rw [weyl,sum_congr rfl (fun y _ => hs y),show ∑ y ∈ ball F n, traceCharacter F (α i y) = 0
    from h₀,mul_zero]

end FunctionFieldBourgain
