import LottTheorems.Simplex.Grid
import LottTheorems.Simplex.GridScale
import LottTheorems.Simplex.RigidMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Corollary 1.3 from Theorem 1.1, along the translated-grid argument of Appendix A. -/
namespace LottTheorems.Simplex
noncomputable section
open MeasureTheory Set

abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)

def latticeVector {d : ℕ} (x : Point d) : Euclid d := WithLp.toLp 2 (fun j => (x j:ℝ))

theorem latticeVector_dist_sq {d : ℕ} (x y : Point d) :
    dist (latticeVector x) (latticeVector y)^2 = (sqDist x y:ℝ) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [sqDist, latticeVector, PiLp.sub_apply]

/-- The Euclidean statement, in standard real coordinates for Lebesgue measure. -/
theorem continuous_of_powerSaving {K d : ℕ} {Δ : Fin K → Point d}
    {i j : Fin K} (hedge : Δ i ≠ Δ j) (hmain : PowerSaving Δ) :
    ∃ b p : ℝ, 0 < b ∧ 0 < p ∧ ∀ (E : Set (RealPoint d)) (α : ℝ),
      MeasurableSet E → E ⊆ Icc (0 : RealPoint d) 1 → 0 < α → α ≤ volume.real E →
      ∃ (x : Euclid d) (U : Euclid d ≃ₗᵢ[ℝ] Euclid d) (scale : ℝ),
        b * α^p ≤ scale ∧ ∀ k, WithLp.ofLp (x + scale • U (latticeVector (Δ k))) ∈ E := by
  classical
  obtain ⟨C,c,hC,hc,hbound⟩ := hmain
  obtain ⟨b,hb,hscale⟩ := exists_gridScale C c hC hc
  let L := dist (latticeVector (Δ i)) (latticeVector (Δ j))
  have hL : 0 < L := by
    apply dist_pos.mpr
    intro he
    apply hedge
    funext t
    have hh := congrArg (fun v : Euclid d => v t) he
    change (Δ i t:ℝ) = (Δ j t:ℝ) at hh
    exact_mod_cast hh
  refine ⟨b/L,c⁻¹,div_pos hb hL,inv_pos.mpr hc,?_⟩
  intro E α hE hcube hα hmass
  have hvol : volume.real (Icc (0:RealPoint d) 1) = 1 := by
    rw [measureReal_def,Real.volume_Icc_pi_toReal]
    · simp
    · intro t; exact zero_le_one
  have hα1 : α ≤ 1 := hmass.trans ((measureReal_mono hcube isCompact_Icc.measure_ne_top).trans_eq hvol)
  obtain ⟨N,hN,hcut,hgrid⟩ := hscale α hα hα1
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hcopy : ∃ u ∈ gridCell d N, HasSimilarCopy Δ (sample N E u) := by
    by_contra! hnone
    have hvol' := volume_le_of_grid_samples hN hE hcube (C*(N:ℝ)^((d:ℝ)-c)) (fun u hu =>
      hbound N hN _ (Finset.filter_subset _ _) (hnone u hu))
    have hid : ((1:ℝ)/N)^d * (C*(N:ℝ)^((d:ℝ)-c)) = C / (N:ℝ)^c := by
      rw [Real.rpow_sub hn, Real.rpow_natCast, div_pow, one_pow]
      field_simp
    linarith [hid]
  obtain ⟨u,_,z,hz,t,ht,he⟩ := hcopy
  let ρ := Real.sqrt t
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have hr (k l : Fin K) : dist (latticeVector (z k)) (latticeVector (z l)) =
      ρ * dist (latticeVector (Δ k)) (latticeVector (Δ l)) := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hρ.le dist_nonneg)).mp
    rw [mul_pow, latticeVector_dist_sq, Real.sq_sqrt ht.le, latticeVector_dist_sq, he]
  have hpos : 0 < dist (latticeVector (z i)) (latticeVector (z j)) := by
    rw [hr]
    exact mul_pos hρ hL
  have h1 : 1 ≤ dist (latticeVector (z i)) (latticeVector (z j)) := by
    have hzz := latticeVector_dist_sq (z i) (z j)
    have hh : 0 < sqDist (z i) (z j) := by
      exact_mod_cast (hzz ▸ sq_pos_of_pos hpos)
    have hh' : (1:ℝ) ≤ sqDist (z i) (z j) := by exact_mod_cast hh
    nlinarith [dist_nonneg (x := latticeVector (z i)) (y := latticeVector (z j))]
  have scaled (k l) : dist (ρ • latticeVector (Δ k)) (ρ • latticeVector (Δ l)) =
      dist (latticeVector (z k)) (latticeVector (z l)) := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hρ, hr]
  obtain ⟨a,U,hU⟩ := rigidMotion_of_dist_eq _ _ i scaled
  let s : Euclid d := WithLp.toLp 2 (fun j => u j - 1/(N:ℝ))
  refine ⟨s + (N:ℝ)⁻¹ • a,U,ρ/(N:ℝ),?_,?_⟩
  · rw [hr] at h1
    have hρ' : 1/L ≤ ρ := (div_le_iff₀ hL).mpr h1
    calc
      b/L * α^c⁻¹ = 1/L*(b*α^c⁻¹) := by ring
      _ ≤ ρ*(1/(N:ℝ)) := mul_le_mul hρ' hgrid (by positivity) hρ.le
      _ = _ := by ring
  · intro k
    have hh := (Finset.mem_filter.mp (hz k)).2
    change gridShift N (z k) + u ∈ E at hh
    convert hh using 1
    have hk := congrArg (fun v : Euclid d => v) (hU k)
    rw [map_smul] at hk
    have hvec : s + (N:ℝ)⁻¹ • a + (ρ/(N:ℝ)) • U (latticeVector (Δ k)) =
        s + (N:ℝ)⁻¹ • latticeVector (z k) := by
      rw [← hk, smul_add, smul_smul, ← add_assoc, div_eq_inv_mul]
    rw [hvec]
    funext l
    change (u l - 1/(N:ℝ)) + (N:ℝ)⁻¹ * (z k l:ℝ) = ((z k l:ℝ)-1)/N + u l
    ring
end
end LottTheorems.Simplex
