import LottTheorems.Simplex.MajorKernel
import LottTheorems.Simplex.AnalyticShiftBox
import LottTheorems.Simplex.ScaleCube

/-! The lift of a convolution to position and residue records, §8.1. -/
namespace LottTheorems.Simplex
open Finset
open scoped Classical
noncomputable section

def majorZero {d : ℕ} (N : ℕ) (F : Point d → ℝ) (z : Point d) : ℝ :=
  if z ∈ box d N then F z else 0

def majorSource {d : ℕ} (q : ℕ) (y : Point d) {ℓ : ℕ} (h : Fin d → Fin ℓ) : Point d :=
  fun k => y k - (q:ℤ) * (h k : ℤ)

def majorSmooth {d : ℕ} (N q ℓ : ℕ) (F : Point d → ℝ) (y : Point d) : ℝ :=
  (∑ h : Fin d → Fin ℓ, majorZero N F (majorSource q y h)) / (ℓ:ℝ)^d

def majorBase {d P q : ℕ} [NeZero q] (x : MajorRecord d P q) : Point d :=
  ((residueLift d q).symm (x.1.val,x.2)).1

def majorInput {d : ℕ} (N q ℓ : ℕ) [NeZero q] (F : Point d → ℝ)
    (x : MajorRecord d (2*N) q) : ℂ := majorSmooth N q ℓ F (majorBase x)

def majorSmoothNorm {d : ℕ} (N q ℓ : ℕ) (F : Point d → ℝ) : ℝ :=
  Real.sqrt (∑' y, majorSmooth N q ℓ F y ^ 2)

theorem majorSmooth_box {d : ℕ} (N q ℓ : ℕ) (F : Point d → ℝ) (y : Point d) :
    majorSmooth N q ℓ F y =
      (∑ x ∈ box d ℓ, majorZero N F (y - cubeShift q x)) / (box d ℓ).card := by
  rw [majorSmooth, card_box, Nat.cast_pow, ← Finset.sum_coe_sort (box d ℓ)
    (fun x => majorZero N F (y - cubeShift q x))]
  congr 1
  apply Fintype.sum_equiv (minorBoxEquiv ℓ d)
  intro h
  apply congrArg (majorZero N F)
  funext k
  simp [majorSource, cubeShift, minorBoxEquiv]

theorem majorSmooth_supported {d N q ℓ : ℕ} (F : Point d → ℝ) {y : Point d}
    (hy : y ∉ box d (N+q*ℓ)) : majorSmooth N q ℓ F y = 0 := by
  rw [majorSmooth_box, sum_eq_zero, zero_div]
  intro x hx
  apply if_neg
  intro h
  exact hy (by simpa using cubeShift_mem_enlarged (q:=q) h hx)

/-- Each y has exactly q^d records when it contributes. -/
theorem majorRecord_l2 {d N q ℓ : ℕ} [NeZero q] (F : Point d → ℝ) (hs : q*ℓ ≤ N) :
    cutL2 (majorInput N q ℓ F) = Real.sqrt ((q:ℝ)^d) * majorSmoothNorm N q ℓ F := by
  let Z := box d (N+q*ℓ)
  let B := box d (2*N)
  let W (p : Point d × (Fin d → ZMod q)) :=
    majorSmooth N q ℓ F ((residueLift d q).symm p).1 ^ 2
  have hW : ∑' p, W p = (q:ℝ)^d * ∑' y, majorSmooth N q ℓ F y ^ 2 := by
    rw [← (residueLift d q).tsum_eq]
    simp only [W,Equiv.symm_apply_apply]
    rw [tsum_eq_sum (s:=Z ×ˢ (Finset.univ : Finset (Fin d → Fin q))) (fun p hp => by
      have hy : p.1 ∉ Z := fun h => hp (Finset.mem_product.mpr ⟨h,mem_univ _⟩)
      rw [majorSmooth_supported F hy, zero_pow (by decide : 2 ≠ 0)]),
      tsum_eq_sum (s:=Z) (fun y hy => by
        rw [majorSmooth_supported F hy, zero_pow (by decide : 2 ≠ 0)]), Finset.sum_product]
    simp [nsmul_eq_mul, Finset.mul_sum]
  have hzero (p : Point d × (Fin d → ZMod q)) (hp : p ∉ B ×ˢ Finset.univ) : W p = 0 := by
    obtain ⟨⟨y,s⟩,rfl⟩ := (residueLift d q).surjective p
    simp only [W,Equiv.symm_apply_apply,majorSmooth]
    suffices hz : ∑ h : Fin d → Fin ℓ, majorZero N F (majorSource q y h) = 0 by
      rw [hz, zero_div, zero_pow (by decide : 2 ≠ 0)]
    apply sum_eq_zero
    intro h _
    apply if_neg
    intro hz
    apply hp
    refine Finset.mem_product.mpr ⟨?_,mem_univ _⟩
    have hu := translated_record_mem_box hz h s
    have he : (fun j => majorSource q y h j + (q:ℤ)*(h j:ℤ) + (s j:ℤ)) =
        (residueLift d q (y,s)).1 := by funext j; simp [majorSource,residueLift]
    rw [he] at hu
    refine mem_box.mpr fun j => ?_
    have hj := mem_box.mp hu j
    omega
  have he : cutL2 (majorInput N q ℓ F)^2 = (q:ℝ)^d * ∑' y, majorSmooth N q ℓ F y ^ 2 := by
    rw [← hW, tsum_eq_sum (s := B ×ˢ Finset.univ) hzero, Finset.sum_product, cutL2_sq,
      Fintype.sum_prod_type, ← Finset.sum_coe_sort B
        (fun x => ∑ r : Fin d → ZMod q, W (x,r))]
    simp only [majorInput,Complex.norm_real,Real.norm_eq_abs,sq_abs,majorBase,W]
    rfl
  rw [majorSmoothNorm, ← Real.sqrt_mul (by positivity), ← he, Real.sqrt_sq (cutL2_nonneg _)]

end
end LottTheorems.Simplex
