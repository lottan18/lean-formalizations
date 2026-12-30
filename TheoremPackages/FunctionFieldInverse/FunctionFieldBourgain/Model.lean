import FunctionFieldBourgain.Centers

/-! Sections 9–11. The monotone projections, their maximal inequality,
and the weighted pieces of the major arc model. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {r : ι → ℕ}

def Hit (s : ℕ) (l : ι → ℕ) (α : ι → Torus F) :=
  ∃ β ∈ centers F ι s, InBox l (α-β)

def kernel (s : ℕ) (w : (ι → Torus F) → ℂ) := arcKernel (centers F ι s) id w

def piece (r : ι → ℕ) (s : ℕ) (w : (ι → Torus F) → ℂ) (n : ℕ)
    (g : (ι → F[X]) → ℂ) :=
  if start r s ≤ n then physical (widths r n) (kernel s w) g else 0

def D (r : ι → ℕ) (s : ℕ) (n : ℕ) (g : (ι → F[X]) → ℂ) :=
  piece r s (fun _ => 1) n g

theorem piece_finite (r : ι → ℕ) (s : ℕ) (w : (ι → Torus F) → ℂ) (n : ℕ)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) : HasFiniteSupport (piece r s w n g) := by
  unfold piece
  split
  · exact physical_finite _ _ hg
  · change (support (0 : (ι → F[X]) → ℂ)).Finite
    simp

theorem hat_active {s : ℕ} {l : ι → ℕ} (hl : ∀ i, 2*s ≤ l i)
    (w : (ι → Torus F) → ℂ) {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g)
    {α β : ι → Torus F} (hb : β ∈ centers F ι s) (h : InBox l (α-β)) :
    hat (physical l (kernel s w) g) α = w β * hat g α := by
  rw [kernel,hat_physical _ _ _ _ hg]
  congr 1
  rw [arcSymbol,sum_eq_single_of_mem β hb]
  · exact if_pos h
  · intro γ hγ hn
    apply if_neg
    intro he
    exact hn (common_center (mem_centers.mp hγ) (mem_centers.mp hb)
      (by simpa [two_mul] using hl) (by simpa [two_mul] using hl) he h)

theorem hat_inactive {s : ℕ} {l : ι → ℕ} (w : (ι → Torus F) → ℂ)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) {α : ι → Torus F} (h : ¬Hit s l α) :
    hat (physical l (kernel s w) g) α = 0 := by
  rw [kernel,hat_physical _ _ _ _ hg,arcSymbol,sum_eq_zero,zero_mul]
  exact fun β hb => if_neg fun ht => h ⟨β,hb,ht⟩

theorem physical_gain {s : ℕ} {l : ι → ℕ} (hl : ∀ i, 2*s ≤ l i)
    {w : (ι → Torus F) → ℂ} {C : ℝ≥0∞} (hw : ∀ β ∈ centers F ι s, ‖w β‖ₑ^2 ≤ C)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) :
    mass (physical l (kernel s w) g) ≤ C * mass g := by
  apply hat_le hg (physical_finite _ _ hg)
  intro α
  by_cases h : Hit s l α
  · obtain ⟨β,hb,h⟩ := h
    rw [hat_active hl _ hg hb h,enorm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (hw _ hb) (by positivity)
  · simp [hat_inactive _ hg h]

theorem physical_contraction {s : ℕ} {l : ι → ℕ} (hl : ∀ i, 2*s ≤ l i)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) :
    mass (physical l (kernel s (fun _ => 1)) g) ≤ mass g := by
  simpa using physical_gain (F:=F) hl (w:=fun _ => 1) (C:=1) (fun _ _ => by simp) hg

theorem Hit.mono {s : ℕ} {m n : ℕ} {α : ι → Torus F}
    (h : Hit s (widths r n) α) (hm : m ≤ n) : Hit s (widths r m) α := by
  obtain ⟨β,hb,h⟩ := h
  exact ⟨β,hb,fun i => (h i).mono (widths_mono _ hm _)⟩

theorem hat_D (hr : ∀ i, 0 < r i) {s n : ℕ} (hn : start r s ≤ n)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) (α : ι → Torus F) :
    hat (D r s n g) α = if Hit s (widths r n) α then hat g α else 0 := by
  rw [D,piece,if_pos hn]
  split
  · rename_i h
    obtain ⟨β,hb,h⟩ := h
    rw [hat_active (widths_ge hr hn) _ hg hb h,one_mul]
  · exact hat_inactive _ hg (by assumption)

theorem D_finite (r : ι → ℕ) (s n : ℕ) {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) :
    HasFiniteSupport (D r s n g) := piece_finite _ _ _ _ hg

theorem D_projections (hr : ∀ i, 0 < r i) (s : ℕ) :
    Projections (D (F:=F) r s) (start r s) where
  vanishes n hn g := by rw [D,piece,if_neg (not_le.mpr hn)]
  finite n _ hg := D_finite _ _ _ hg
  contraction n g hg := by
    unfold D piece
    split
    · exact physical_contraction (widths_ge hr (by assumption)) hg
    · simp [mass]
  shell m n hm hmn g hg := by
    let u : Bool → (ι → F[X]) → ℂ := fun b => if b then D r s m g - D r s n g else D r s n g
    have hu (b) : HasFiniteSupport (u b) := by
      cases b
      · exact D_finite _ _ _ hg
      · exact (D_finite _ _ _ hg).sub (D_finite _ _ _ hg)
    have h (α) : (∑ b, ‖hat (u b) α‖ₑ^2) ≤ 1 * ‖hat (D r s m g) α‖ₑ^2 := by
      simp only [Fintype.sum_bool,u,if_true,Bool.false_eq_true,if_false,one_mul,
        hat_sub (D_finite r s m hg) (D_finite r s n hg),hat_D hr hm hg,
        hat_D hr (hm.trans hmn) hg]
      by_cases h : Hit s (widths r n) α
      · simp [h,h.mono hmn]
      · simp [h]
    simpa [Fintype.sum_bool,u] using hat_family_le univ (D_finite r s m hg) hu h
  restrict l n m hl hln hnm g hg := by
    have hn := hl.trans hln
    have hm := hn.trans hnm
    apply hat_eq ((D_finite _ _ _ hg).sub (D_finite _ _ _ hg))
      (D_finite _ _ _ ((D_finite _ _ _ hg).sub (D_finite _ _ _ hg)))
    intro α
    rw [hat_D hr hn ((D_finite r s l hg).sub (D_finite r s m hg)),
      hat_sub (D_finite r s l hg) (D_finite r s m hg),
      hat_sub (D_finite r s n hg) (D_finite r s m hg),hat_D hr hl hg,hat_D hr hm hg,
      hat_D hr hn hg]
    by_cases h : Hit s (widths r n) α
    · simp [h,h.mono hln]
    · simp [h,mt (fun hh : Hit s (widths r m) α => hh.mono hnm) h]

theorem D_maximal (hr : ∀ i, 0 < r i) (s : ℕ) :
    Dmax (D (F:=F) r s) (start r s) (loss (start r s) (period F s).natDegree) := by
  apply Dmax_of_physical hr (period_monic F s) (kernel_periodic s (fun _ => 1))
    _ (D_projections hr s)
  · exact fun _ hg => physical_contraction (fun _ => degree_period_ge F s) hg
  · intro n hn g
    rw [D,piece,if_pos hn]
    rfl


theorem piece_factor (hr : ∀ i, 0 < r i) (s : ℕ) (w : (ι → Torus F) → ℂ)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) (n : ℕ) :
    piece r s w n g =
    D r s n (physical (widths r (start r s)) (kernel s w) g) := by
  by_cases hn : start r s ≤ n
  · apply hat_eq (D_finite r s n (physical_finite _ _ hg)) (piece_finite r s w n hg)
    intro α
    rw [hat_D hr hn (physical_finite _ _ hg),piece,if_pos hn]
    split
    · rename_i h
      obtain ⟨β,hb,h⟩ := h
      rw [hat_active (widths_ge hr hn) _ hg hb h,
        hat_active (widths_ge hr (le_refl (start r s))) _ hg hb
          (fun i => (h i).mono (widths_mono _ hn _))]
    · exact hat_inactive _ hg (by assumption)
  · rw [D,piece,piece,if_neg hn,if_neg hn]

/-- Proposition 9.1 before absorbing the logarithmic loss into Gauss decay. -/
theorem Crosc (hr : ∀ i, 0 < r i) (s : ℕ) {w : (ι → Torus F) → ℂ} {C : ℝ≥0∞}
    (hw : ∀ β ∈ centers F ι s, ‖w β‖ₑ^2 ≤ C)
    {g : (ι → F[X]) → ℂ} (hg : HasFiniteSupport g) (τ : Times) (m : ℕ) :
    ∑' x, oscillation τ m (fun n => piece r s w n g x) ≤
      9 * loss (start r s) (period F s).natDegree * (C * mass g) := by
  simp_rw [piece_factor hr s w hg]
  apply (Drosc (D_projections hr s) (D_maximal hr s) (physical_finite _ _ hg) τ m).trans
  exact mul_le_mul_of_nonneg_left
    (physical_gain (widths_ge hr (le_refl (start r s))) hw hg) (by positivity)

end FunctionFieldBourgain
