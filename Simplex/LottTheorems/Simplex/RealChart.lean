import LottTheorems.Simplex.RealChartDerivative
import LottTheorems.Simplex.RealChartInverse

/-! A real chart for perturbed squared distances and complementary coordinates.
Dilation by √(3/2)/B brings the reference simplex into the interior of the box.
All radii are fixed before choosing the lattice mesh. -/

namespace LottTheorems.Simplex
noncomputable section
namespace RealChart
open Real
variable {K d : ℕ}

theorem uniform_coordinate_bound (x : RealVertices K d) (i : Fin K) (j : Fin d) :
    |x i j| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (x i) j).trans (norm_le_pi_norm x i)

theorem center_interior (Δ : Fin K → Point d) :
    ∃ B : ℕ, 1 < B ∧ ∃ r : ℝ, 0 < r ∧ r^2 = (3:ℝ)/(2*(B:ℝ)^2) ∧
      ∀ i j, 1/4 ≤ center Δ r i j ∧ center Δ r i j ≤ 3/4 := by
  let u : RealVertices K d := fun i j => Δ i j
  let c := √(3/2 : ℝ)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,hB⟩ := exists_nat_gt (4*c*‖u‖ + 1)
  have hBℝ : (1:ℝ) < B := lt_of_le_of_lt (by simp only [le_add_iff_nonneg_left]; positivity) hB
  have hB₁ : 1 < B := by exact_mod_cast hBℝ
  have hp : (0:ℝ) < B := by linarith
  refine ⟨B,hB₁,c/B,by positivity,?_,?_⟩
  · rw [div_pow,show c^2 = (3:ℝ)/2 from Real.sq_sqrt (by norm_num)]
    ring
  · intro i j
    have h : |c / (B:ℝ) * u i j| ≤ 1 / 4 := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < c/(B:ℝ))]
      apply (mul_le_mul_of_nonneg_left (uniform_coordinate_bound u i j)
        (by positivity : 0 ≤ c/(B:ℝ))).trans
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hp (by norm_num)]
      linarith
    change 1/4 ≤ 1/2 + c/(B:ℝ) * u i j ∧ 1/2 + c/(B:ℝ) * u i j ≤ 3/4
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

theorem target_radius (Δ : Fin K → Point d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/8 ∧ a ≤ δ ∧
      ∀ s t : ℝ, |s-t| ≤ a → ∀ v : SimplexEdge K → ℝ, ‖v‖ ≤ a →
        ‖realTarget Δ s + v - realTarget Δ t‖ ≤ δ := by
  let M := ‖realTarget Δ 1‖
  have hM : 0 ≤ M := norm_nonneg _
  let a := min (1/8) (δ / (M+1))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have he : a * (M+1) ≤ δ := (le_div_iff₀ (by positivity : 0 < M+1)).mp (min_le_right _ _)
  refine ⟨a,ha,min_le_left _ _,by nlinarith,?_⟩
  intro s t h v hv
  have ht : realTarget Δ s + v - realTarget Δ t = (s-t) • realTarget Δ 1 + v := by
    funext e
    simp [realTarget]
    ring
  rw [ht]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_right h hM) hv).trans (by linarith)

theorem chart {Δ : Fin K → Point d} (hne : Nondegenerate Δ) : HasRealChart Δ := by
  obtain ⟨B,hB,r,hr,hr₂,hbox⟩ := center_interior Δ
  obtain ⟨P,δ,hδ,hcover⟩ := covers (strictDerivative _) (fullRank hne hr)
  obtain ⟨a,ha,ha₈,haδ,hsmall⟩ := target_radius Δ hδ
  refine ⟨B,hB,a,ha,P,P (center Δ r),?_⟩
  intro s hs v hv w hw
  have hh : ‖realTarget Δ s + v - realDistances (center Δ r)‖ ≤ δ := by
    rw [distances_center,hr₂]
    exact hsmall _ _ hs v hv
  obtain ⟨x,hx,hd,hp⟩ := hcover _ hh w (hw.trans haδ)
  refine ⟨x,?_,hd,hp⟩
  intro i j
  have h := (uniform_coordinate_bound _ i j).trans hx
  rw [Pi.sub_apply, Pi.sub_apply, abs_le] at h
  constructor <;> linarith [(hbox i j).1,(hbox i j).2]
end RealChart

/-- The real chart required for the lattice approximation. The construction
works already for an arbitrary affinely independent real embedding. -/
theorem hasRealChart {k d : ℕ} {Δ : Fin (k+1) → Point d} (_hK : 3 ≤ k+1)
    (_hd : 4*(k+1)+4 ≤ d) (hne : Nondegenerate Δ) : HasRealChart Δ :=
  RealChart.chart hne
end
end LottTheorems.Simplex
