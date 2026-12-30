import Early.SumIndexPositive
import Early.SumRealInverse

/-! Corollary 3.2 of arXiv:2307.06874. For an integer exponent
model, apply the positive integer form of Freiman’s 3k−3 theorem.
Exponentiation preserves lengths and disjointness.

Proof detail for §§2.2 and 3. The paper passes through an integer
Freiman model by encoding exponent vectors in a fixed base. Here the
logarithms either lie on a rational line, where clearing denominators
gives the integer model directly, or admit a second additive coordinate.
In the latter case the planar equality theorem gives both progressions
on the logarithmic scale before exponentiating. This avoids having to
extend an inverse map to unoccupied places of a progression. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct
open Index

theorem geometric_segment (x r : ℝ) (a d n : ℕ) :
    (segment a d n).image (fun i => x*r^i) = geometric (x*r^a) (r^d) n := by
  rw [segment,image_image,geometric]
  apply image_congr
  intro i _
  rw [Function.comp_apply,pow_add,mul_comm i d,pow_mul,← mul_assoc]

variable {A : Finset ℝ}

theorem GeometricModel.three (hm : GeometricModel A) (hk : 7 ≤ A.card)
    (h : (A*A).card ≤ 3*A.card-3) :
    (∃ x r : ℝ, 0 < x ∧ 1 < r ∧ A ⊆ geometric x r (2*A.card+1)) ∨ TwoRealGP A := by
  obtain ⟨x,r,S,hx,hr,hp,hc,hc',he⟩ := hm
  have hpos (a : ℕ) : 0 < x*r^a := mul_pos hx (pow_pos (zero_lt_one.trans hr) _)
  rcases positive_three hp (by omega) (by omega) with ⟨a,d,hd,hs⟩|⟨a,b,d,m,n,hd,hm,hn,hj,hs⟩
  · left
    refine ⟨x*r^a,r^d,hpos _,one_lt_pow₀ hr hd.ne',?_⟩
    have ht : S ⊆ segment a d (2*A.card+1) :=
      hs.trans (image_mono _ (range_mono (by omega)))
    conv_lhs => rw [he]
    rw [← geometric_segment]
    exact image_mono _ ht
  right
  refine ⟨x*r^a,x*r^b,r^d,m,n,hpos _,hpos _,one_lt_pow₀ hr hd.ne',hm,hn,?_,?_⟩
  · rw [← geometric_segment,← geometric_segment]
    exact (disjoint_image (gp_strict hx hr).injective).mpr hj
  rw [he,hs,image_union,geometric_segment,geometric_segment]

/-- Corollary 3.2, including the 2k+1 bound on the first progression. -/
theorem corollary_3_2 (hp : ∀ a ∈ A, 0 < a) (hk : 7 ≤ A.card)
    (h : (A*A).card ≤ 3*A.card-3) :
    (∃ x r : ℝ, 0 < x ∧ 1 < r ∧ A ⊆ geometric x r (2*A.card+1)) ∨ TwoRealGP A := by
  rcases geometric_model_three hp hk h with hm|ht
  · exact hm.three hk h
  exact Or.inr ht

end Early.SumProduct
end
