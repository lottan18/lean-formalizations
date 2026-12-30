import GroupIntersective.ArithmeticLevel
import GroupIntersective.LevelProjection

/-! The arithmetic level-d inequality. The lower bound in terms of X
and the upper bound 1/2 on α are retained in Theorem A. With the present
normalizations only positivity, d ≥ 1 and d ≤ log(1/α)/128 are needed. -/
noncomputable section
open Finset
open scoped Classical
namespace GroupIntersective

theorem theorem_A : Theorem_A := by
  intro α X Q d f ha _ hX _ hp hc hd hl hf
  apply or_iff_not_imp_right.mpr
  intro hn
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hL : 128 ≤ loss α := by linarith
  rcases Q.eq_empty_or_nonempty with he|hne
  · have he' : Q.powersetCard d = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hs
      have hu := card_le_card hsub
      rw [he,card_empty,hc] at hu
      omega
    rw [levelEnergy,he',sum_empty]
    have : 0 < loss α := by linarith
    positivity
  have h : GS.Flat α X Q f := by
    refine ⟨ha,hL,hX,hne,fun i hi => (hp i hi).1,fun i hi => (hp i hi).2,hc,hf,?_⟩
    intro S hs hs' hu r
    exact le_of_not_gt fun hg => hn ⟨S,r,hs,hs',hu,hg⟩
  have hu := h.induction_bound (empty_subset Q) (z := 0) (by simp) (d := d) (by simpa using hl)
  have he : GS.restricted X f ∅ 0 = (fun n => f n / (X:ℂ)) := by
    funext n; simp [GS.restricted,GS.kernel]
  simp only [sdiff_empty,he,mul_one,GS.ceiling,GS.budget,card_empty,pow_zero] at hu
  rw [GS.norm_energy f d h.Xpos h.positive h.cop]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg X)).trans ?_
  have hl' := h.loss_pos
  calc
    _ = α^2*X^2*(4*((2048*loss α/d)^d)) := by ring
    _ ≤ α^2*X^2*((4:ℝ)^d*((2048*loss α/d)^d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by norm_num) (by omega : d ≠ 0)) (by positivity)) (by positivity)
    _ = _ := by rw [←mul_pow (4:ℝ),show (4:ℝ)*(2048*loss α/d)=2^13*loss α/d by ring]

end GroupIntersective
