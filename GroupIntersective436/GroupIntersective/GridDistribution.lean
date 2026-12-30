import GroupIntersective.GridCRT
import GroupIntersective.Blocks

/-! The product-space average and the average on [X] agree up to
the endpoint discrepancy for every local function. -/
noncomputable section
open Finset
open scoped Classical
namespace GroupIntersective.GS

variable {S Q : Finset ℕ} {X : ℝ}

def pointOf (S : Finset ℕ) (b : ZMod (modulus S)) := patch S 0 (residues b.val)

theorem cast_val {q : ℕ} [NeZero q] (b : ZMod q) :
    ((b.val:ℤ):ZMod q) = b := by simp

theorem grid_image [NeZero (modulus S)] (hp : ∀ q ∈ S, 0 < q)
    (hc : (↑S : Set ℕ).Pairwise Nat.Coprime) :
    Function.Injective (pointOf S) ∧ univ.image (pointOf S) = grid S := by
  have hi : Function.Injective (pointOf S) := by
    intro a b h
    have h' := (all_mod hp hc (a.val:ℤ) b.val).mpr
      (fun i hi => by simpa [pointOf,patch,hi] using congrFun h i)
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr h'
  refine ⟨hi,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    refine mem_grid.mpr ⟨fun q hq => ?_,fun q hq => by simp [pointOf,patch,hq]⟩
    simpa [pointOf,patch,hq] using residues_lt b.val (hp q hq)
  · rw [card_image_of_injective _ hi,card_univ,ZMod.card,card_grid]

theorem class_length (hX : 0 ≤ X) {q : ℕ} (hq : 0 < q) (b : ZMod q) :
    |((fiber (box X) b).card:ℝ) - X/q| ≤ 1 := by
  have h := Sieve.residue_count hq b hX
  rw [← box_spanI,sub_zero] at h
  exact h

theorem residue_compare (hX : 0 ≤ X) (hp : ∀ q ∈ S, 0 < q)
    (hc : (↑S : Set ℕ).Pairwise Nat.Coprime) {g : Point → ℝ} {M : ℝ}
    (hl : ∀ x y : Point, (∀ i ∈ S, x i = y i) → g x = g y) (hg : ∀ x, |g x| ≤ M) :
    (∑ n ∈ box X, g (residues n)) ≤ X * avg S g + (modulus S:ℝ)*M := by
  let : NeZero (modulus S) := ⟨(mod_pos hp).ne'⟩
  obtain ⟨hi,he⟩ := grid_image hp hc
  rw [avg,←he,sum_image hi.injOn,←fiber_sum _ (modulus S),←mul_div_assoc,←div_mul_eq_mul_div,
    show (modulus S:ℝ)*M = ∑ _b : ZMod (modulus S), M by simp [ZMod.card],
    mul_sum,←sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have hu : ∀ n ∈ fiber (box X) b, g (residues n) = g (pointOf S b) := by
    intro n hn
    apply hl
    intro q hq
    simp only [pointOf,patch,if_pos hq]
    apply (all_mod hp hc n b.val).mp _ q hq
    rw [←ZMod.intCast_eq_intCast_iff,cast_val]
    exact (mem_filter.mp hn).2
  rw [sum_congr rfl hu,sum_const,nsmul_eq_mul]
  have ht := mul_le_mul (class_length hX (mod_pos hp) b) (hg (pointOf S b))
    (abs_nonneg _) (by norm_num)
  rw [←abs_mul,one_mul] at ht
  linarith [(le_abs_self _).trans ht]

end GroupIntersective.GS
