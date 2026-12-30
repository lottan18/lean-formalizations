import FunctionFieldBourgain.Plancherel

/-! Sections 7 and 9. Reduced rational vectors are indexed by the
fractional series itself and the degree of its least monic denominator.
In residue coordinates, hα is integral iff α vanishes on multiples of h. -/
noncomputable section
namespace FunctionFieldBourgain
open Polynomial Finset Function
open scoped Classical ENNReal
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

def Denominator (h : F[X]) (β : ι → Torus F) := ∀ i y, h ∣ y → β i y = 0

def Height (β : ι → Torus F) (s : ℕ) :=
  (∃ h : F[X], h.Monic ∧ h.natDegree = s ∧ Denominator h β) ∧
    ∀ h : F[X], h.Monic → Denominator h β → s ≤ h.natDegree

omit [Fintype ι] [Fintype F] in
theorem height_unique {s t : ℕ} {β : ι → Torus F} (hs : Height β s) (ht : Height β t) :
    s = t := by
  obtain ⟨⟨h,hm,rfl,hh⟩,hu⟩ := hs
  obtain ⟨⟨g,gm,rfl,hg⟩,gu⟩ := ht
  exact le_antisymm (hu _ gm hg) (gu _ hm hh)

omit [Fintype ι] [Fintype F] in
theorem height_of_denom {β : ι → Torus F} {h : F[X]} (hm : h.Monic)
    (hh : Denominator h β) : ∃ s ≤ h.natDegree, Height β s := by
  let P (s : ℕ) := ∃ g : F[X], g.Monic ∧ g.natDegree = s ∧ Denominator g β
  have hP : ∃ s, P s := ⟨_,h,hm,rfl,hh⟩
  exact ⟨Nat.find hP,Nat.find_min' hP ⟨h,hm,rfl,hh⟩,Nat.find_spec hP,
    fun g hg hβ => Nat.find_min' hP ⟨g,hg,rfl,hβ⟩⟩

omit [Fintype ι] in
theorem rational_separation {s t : ℕ} {β γ : ι → Torus F}
    (hβ : Height β s) (hγ : Height γ t)
    (h : ∀ i, ∀ f ∈ ball F (s+t), β i f = γ i f) : β = γ := by
  obtain ⟨⟨a,ha,rfl,ha'⟩,_⟩ := hβ
  obtain ⟨⟨b,hb,rfl,hb'⟩,_⟩ := hγ
  funext i
  apply LinearMap.ext
  intro f
  have he : f %ₘ (a*b) ∈ ball F (a.natDegree+b.natDegree) := by
    rw [mem_ball,← natDegree_mul ha.ne_zero hb.ne_zero,
      ← degree_eq_natDegree (ha.mul hb).ne_zero]
    exact degree_modByMonic_lt _ (ha.mul hb)
  have heq : β i (f %ₘ (a*b) + a*b*(f /ₘ (a*b))) = γ i (f %ₘ (a*b) + a*b*(f /ₘ (a*b))) := by
    rw [map_add,map_add,h i _ he,ha' i _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
      hb' i _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)]
  rwa [modByMonic_add_div] at heq

theorem heights_finite (F ι : Type*) [Field F] [Fintype F] [Fintype ι] (s : ℕ) :
    {β : ι → Torus F | Height β s}.Finite := by
  let f (β : ι → Torus F) (i) (x : ↥(ball F (s+s))) := β i x
  refine Set.Finite.of_injOn (f:=f) ?_ ?_ (Set.finite_univ : (Set.univ : Set (ι → ↥(ball F (s+s)) → F)).Finite)
  · exact fun _ _ => Set.mem_univ _
  · exact fun _ hb _ hc he => rational_separation hb hc
      (fun i y hy => congrFun (congrFun he i) ⟨y,hy⟩)

def centers (F ι : Type*) [Field F] [Fintype F] [Fintype ι] (s : ℕ) :=
  (heights_finite F ι s).toFinset

@[simp] theorem mem_centers {s : ℕ} {β : ι → Torus F} :
    β ∈ centers F ι s ↔ Height β s := Set.Finite.mem_toFinset _

omit [Fintype ι] in
theorem common_center {s t : ℕ} {β γ α : ι → Torus F} {l m : ι → ℕ}
    (hβ : Height β s) (hγ : Height γ t)
    (hl : ∀ i, s+t ≤ l i) (hm : ∀ i, s+t ≤ m i)
    (hb : InBox l (α-β)) (hc : InBox m (α-γ)) : β = γ := by
  apply rational_separation hβ hγ
  intro i y hy
  have h₁ : α i y - β i y = 0 := (hb i).mono (hl i) _ hy
  have h₂ : α i y - γ i y = 0 := (hc i).mono (hm i) _ hy
  exact (sub_eq_zero.mp h₁).symm.trans (sub_eq_zero.mp h₂)

theorem kernel_periodic (s : ℕ) (w : (ι → Torus F) → ℂ) :
    KernelPeriodic (period F s) (arcKernel (centers F ι s) id w) := by
  intro u a
  apply sum_congr rfl
  intro β hb
  obtain ⟨h,hm,hd,hh⟩ := (mem_centers.mp hb).1
  have he : phase β (scaleBy (period F s) u) = 1 := by
    rw [phase,dotResidue,sum_eq_zero]
    · exact AddChar.map_zero_eq_one _
    · intro i _
      exact hh i _ (dvd_mul_of_dvd_left (dvd_period (mem_monics.mpr ⟨hm,hd⟩)) _)
  simp only [id_eq,phase_neg,phase_add,he,one_mul]

def maxR (r : ι → ℕ) := max 1 (univ.sup r)

def start (r : ι → ℕ) (s : ℕ) := 8 * maxR r * s + 1

def widths (r : ι → ℕ) (n : ℕ) (i : ι) := r i * n

theorem maxR_pos (r : ι → ℕ) : 0 < maxR r := le_max_left 1 _

theorem maxR_le (r : ι → ℕ) (i : ι) : r i ≤ maxR r :=
  (le_sup (f:=r) (mem_univ i)).trans (le_max_right _ _)

theorem start_ge (r : ι → ℕ) (s : ℕ) : 8*s < start r s := by
  have hh : 8 ≤ 8 * maxR r := Nat.le_mul_of_pos_right _ (maxR_pos r)
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hh)

omit [Fintype ι] in
theorem widths_mono (r : ι → ℕ) {m n} (h : m ≤ n) (i : ι) :
    widths r m i ≤ widths r n i := Nat.mul_le_mul_left _ h

theorem widths_ge {r : ι → ℕ} (hr : ∀ i, 0 < r i) {s n} (hn : start r s ≤ n) (i : ι) :
    2*s ≤ widths r n i := by
  have := start_ge r s
  exact le_trans (by omega : 2*s ≤ n) (Nat.le_mul_of_pos_left _ (hr i))

end FunctionFieldBourgain
