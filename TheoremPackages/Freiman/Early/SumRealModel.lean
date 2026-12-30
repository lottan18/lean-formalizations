import Early.SumRealLogs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The integral model on a rational line

Fix a nonzero normalized logarithm u and a rational linear form f
with f(u) = 1. If the corresponding slopes are constant, every b
equals f(b) times u. Clear all denominators at once and shift the
indices by one to use the positive-integer version of Freiman's theorem. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct
namespace RealLogs
variable {A B : Finset ℝ} {u m x r : ℝ}

theorem index_products (x r : ℝ) (S : Finset ℕ) :
    S.image (fun i => x*r^i) * S.image (fun i => x*r^i) =
      (S+S).image (fun i => (x*x)*r^i) := by
  have h (i j : ℕ) : (x*x)*r^(i+j) = x*r^i * (x*r^j) := by rw [pow_add]; ring
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨i+j,mem_add.mpr ⟨i,hi,j,hj,rfl⟩,h i j⟩
  · intro hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp ht
    exact mem_mul.mpr ⟨_,mem_image_of_mem _ hi,_,mem_image_of_mem _ hj,(h i j).symm⟩

theorem model_of_image {S : Finset ℕ} (hx : 0 < x) (hr : 1 < r)
    (hs : ∀ i ∈ S, 0 < i) (he : A = S.image (fun i => x*r^i)) : GeometricModel A := by
  refine ⟨x,r,S,hx,hr,hs,?_,?_,he⟩
  · rw [he,card_image_of_injective _ (gp_strict hx hr).injective]
  · rw [he,index_products,card_image_of_injective _ (gp_strict (mul_pos hx hx) hr).injective]

theorem clear_denominators (hu : 0 < u) (hp : ∀ b ∈ B, 0 < b) (f : ℝ → ℚ)
    (hf : ∀ b ∈ B, b = (f b : ℝ) * u) :
    ∃ d : ℝ, 0 < d ∧ ∀ b ∈ insert 0 B, ∃ j : ℕ, (j:ℝ)*d = b := by
  let D := ∏ b ∈ B, (f b).den
  have hD : 0 < D := prod_pos fun b _ => Rat.den_pos (f b)
  refine ⟨u / D,by positivity,?_⟩
  intro b hb
  rcases mem_insert.mp hb with rfl|hb
  · exact ⟨0,by simp⟩
  obtain ⟨s,hs⟩ := dvd_prod_of_mem (fun b => (f b).den) hb
  have hd : 0 < ((f b).den:ℝ) := Nat.cast_pos.mpr (Rat.den_pos _)
  have he : b * (f b).den = ((f b).num:ℝ)*u := by
    calc
      _ = ((f b : ℝ)*u) * (f b).den := congrArg (· * ((f b).den:ℝ)) (hf b hb)
      _ = _ := by rw [Rat.cast_def]; field_simp
  apply Projection.nonneg_multiple (by positivity) (hp b hb).le
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(f b).num * (s:ℤ),?_⟩
  have hs' : (D:ℝ) = (f b).den * (s:ℝ) := by exact_mod_cast hs
  rw [zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,← mul_div_assoc,div_eq_iff (by positivity),
    hs',← mul_assoc b,he]
  ring

theorem model_of_line (hm : 0 < m) (hp : ∀ b ∈ B, 0 < b)
    (he : A = (insert 0 B).image (restore m)) (hu : 0 < u)
    (f : ℝ → ℚ) (hf : ∀ b ∈ B, b = (f b : ℝ) * u) : GeometricModel A := by
  obtain ⟨d,hd,h⟩ := clear_denominators hu hp f hf
  choose! j hj using h
  let S := (insert 0 B).image (fun b => j b + 1)
  apply model_of_image (S := S) (mul_pos hm (Real.exp_pos (-d))) (Real.one_lt_exp_iff.mpr hd)
  · intro i hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hi
    exact Nat.succ_pos _
  · unfold S
    rw [he,image_image]
    apply image_congr
    intro b hb
    change m * Real.exp b = (m * Real.exp (-d)) * (Real.exp d)^(j b + 1)
    rw [← Real.exp_nat_mul,mul_assoc,← Real.exp_add,Nat.cast_add,Nat.cast_one]
    congr 2
    linarith [hj b hb]

theorem model_or_projection (hm : 0 < m) (hp : ∀ b ∈ B, 0 < b)
    (he : A = (insert 0 B).image (restore m)) (hb : B.Nonempty) :
    GeometricModel A ∨ ∃ v : ℝ → ℝ, AdditiveOn v B ∧
      2 ≤ (B.image (fun b => v b / b)).card := by
  obtain ⟨u,hu⟩ := hb
  have hu' := hp u hu
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hu'.ne'
  let v : ℝ → ℝ := fun b => (f b : ℝ)
  by_cases hs : 2 ≤ (B.image (fun b => v b / b)).card
  · refine Or.inr ⟨v,?_,hs⟩
    intro a _ b _
    dsimp [v]
    rw [map_add,Rat.cast_add]
  · apply Or.inl
    apply model_of_line hm hp he hu' f
    intro b hb
    have hc := card_le_one.mp (show (B.image (fun b => v b / b)).card ≤ 1 by omega)
    have h : v b / b = v u / u := hc _ (mem_image_of_mem _ hb) _ (mem_image_of_mem _ hu)
    rw [div_eq_div_iff (hp b hb).ne' hu'.ne'] at h
    dsimp [v] at h
    rw [hf,Rat.cast_one,one_mul] at h
    exact h.symm

end RealLogs
end Early.SumProduct
end
