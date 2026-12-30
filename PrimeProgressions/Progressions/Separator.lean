import Progressions.Separation
import Mathlib.Tactic.FunProp

open Finset
noncomputable section
namespace Progressions.Model

variable {d N : ℕ} [NeZero N]
local notation "G" => Box d N

def corr (f g u : G → ℝ) := mass (fun x => (f x - g x) * u x)

theorem corr_continuous (f u : G → ℝ) : Continuous (fun g => corr f g u) := by
  unfold corr mass
  fun_prop

theorem corr_affine (f g h u : G → ℝ) (a b : ℝ) (hab : a+b=1) :
    corr f (a • g + b • h) u = a * corr f g u + b * corr f h u := by
  unfold corr mass
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,← add_div,
    mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  linear_combination -(f x * u x) * hab

def TestModel (f : G → ℝ) (F : Set (G → ℝ)) (ε : ℝ) : Prop :=
  ∃ g : G → ℝ, Bounded g (fun _ => 1) ∧ ∀ u ∈ F, |corr f g u| ≤ ε

omit [NeZero N] in
theorem cube_mem {g : G → ℝ} :
    g ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => 1) ↔ Bounded g (fun _ => 1) :=
  ⟨fun h x => ⟨h.1 x,h.2 x⟩,fun h => ⟨fun x => (h x).1,fun x => (h x).2⟩⟩

theorem separator {F : Set (G → ℝ)} {f : G → ℝ} {ε : ℝ} (he : 0 < ε)
    (h : ¬ TestModel f F ε) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → G → ℝ) (c : ι → ℝ),
      (∀ i, U i ∈ F) ∧ (∑ i, |c i|) = 1 ∧
      ∀ g : G → ℝ, Bounded g (fun _ => 1) →
        ε < corr f g (fun x => ∑ i, c i * U i x) := by
  classical
  let C := Set.Icc (fun _ : G => (0:ℝ)) (fun _ => 1)
  have hk : IsCompact C := isCompact_Icc
  let V (u : F) := {g : G → ℝ | ε < |corr f g u.val|}
  have hop (u : F) : IsOpen (V u) := isOpen_lt continuous_const (corr_continuous f u.val).abs
  have hcov : C ⊆ ⋃ u, V u := by
    intro g hg
    by_contra hn
    apply h
    refine ⟨g,cube_mem.mp hg,fun u hu => le_of_not_gt (fun hlt => ?_)⟩
    exact hn (Set.mem_iUnion.mpr ⟨⟨u,hu⟩,hlt⟩)
  obtain ⟨S,hS⟩ := hk.elim_finite_subcover V hop hcov
  let U := fun i : S => i.val.val
  let A := fun g : G → ℝ => fun i : S => corr f g (U i)
  have hA : Continuous A := continuous_pi fun i => corr_continuous f (U i)
  have hc : Convex ℝ (A '' C) := by
    rintro _ ⟨g,hg,rfl⟩ _ ⟨g',hg',rfl⟩ a b ha hb hab
    refine ⟨a • g + b • g',(convex_Icc _ _) hg hg' ha hb hab,?_⟩
    exact funext fun i => corr_affine _ _ _ _ a b hab
  have hn : (A '' C).Nonempty :=
    ⟨_,fun _ => 0,cube_mem.mpr (fun _ => ⟨le_rfl,zero_le_one⟩),rfl⟩
  have hb : ∀ v ∈ A '' C, ∃ i, ε < |v i| := by
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨u,hu,hv⟩ := Set.mem_iUnion₂.mp (hS hg)
    exact ⟨⟨u,hu⟩,hv⟩
  obtain ⟨c,heq,hl⟩ := normalize_separation _ hn hc (hk.image hA) he hb
  refine ⟨S,inferInstance,U,c,fun i => i.val.property,heq,fun g hg => ?_⟩
  apply (hl _ ⟨g,cube_mem.mpr hg,rfl⟩).trans_eq
  unfold A corr
  simp only [mul_sum]
  rw [mass_sum (f:=fun i x => (f x - g x) * (c i * U i x))]
  refine sum_congr rfl fun i _ => ?_
  rw [← mass_smul]
  congr 1
  ext x
  ring

end Progressions.Model
