import Progressions.FormsInput

open Finset
noncomputable section
namespace Progressions.Repair
open Model
variable {d N : ℕ} [NeZero N]
local notation "G" => Box d N

def pair (f g : G → ℝ) := mass (fun x => f x * g x)
def unit (f : G → ℝ) := ∀ x, |f x| ≤ 1
def detects (D : G → ℝ) (F : Set (G → ℝ)) (a b : ℝ) :=
  ∀ f : G → ℝ, unit f → a ≤ pair f D → ∃ t ∈ F, b < |pair f t|

theorem pair_cont (t : G → ℝ) : Continuous (fun f => pair f t) := by
  unfold pair mass
  fun_prop

theorem pair_affine (f g u : G → ℝ) (a b : ℝ) :
    pair (a • f + b • g) u = a * pair f u + b * pair g u := by
  unfold pair
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,mass_add,mass_smul]

theorem separate {a ε : ℝ} (he : 0 < ε) {D : G → ℝ} {F : Set (G → ℝ)}
    (hD : unit D) (h : detects D F a ε) (hlarge : a ≤ pair D D) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → G → ℝ) (c : ι → ℝ),
      (∀ i, U i ∈ F) ∧ (∑ i, |c i|) = 1 ∧
      ∀ g : G → ℝ, unit g → a ≤ pair g D →
        ε < pair g (fun x => ∑ i, c i * U i x) := by
  classical
  let B := Set.Icc (fun _ : G => (-1:ℝ)) (fun _ => 1)
  let C := B ∩ {f | a ≤ pair f D}
  have hm (f : G → ℝ) : f ∈ C ↔ unit f ∧ a ≤ pair f D := by
    exact and_congr ⟨fun h x => abs_le.mpr ⟨h.1 x,h.2 x⟩,
      fun h => ⟨fun x => (abs_le.mp (h x)).1,fun x => (abs_le.mp (h x)).2⟩⟩ Iff.rfl
  have hk : IsCompact C := isCompact_Icc.inter_right (isClosed_le continuous_const (pair_cont D))
  have hcv : Convex ℝ C := by
    apply (convex_Icc _ _).inter
    intro f hf g hg u v hu hv huv
    change a ≤ pair (u • f + v • g) D
    rw [pair_affine]
    exact (show a = u*a + v*a by rw [← add_mul,huv,one_mul]).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left hf hu) (mul_le_mul_of_nonneg_left hg hv))
  let V (t : F) := {f : G → ℝ | ε < |pair f t.val|}
  have hop (t : F) : IsOpen (V t) := isOpen_lt continuous_const (pair_cont t.val).abs
  have hcov : C ⊆ ⋃ t, V t := by
    intro f hf
    obtain ⟨t,ht,ht'⟩ := h f ((hm f).mp hf).1 ((hm f).mp hf).2
    exact Set.mem_iUnion.mpr ⟨⟨t,ht⟩,ht'⟩
  obtain ⟨S,hS⟩ := hk.elim_finite_subcover V hop hcov
  let U := fun i : S => i.val.val
  let A := fun g : G → ℝ => fun i : S => pair g (U i)
  have hA : Continuous A := continuous_pi fun i => pair_cont (U i)
  have hc : Convex ℝ (A '' C) := by
    rintro _ ⟨g,hg,rfl⟩ _ ⟨g',hg',rfl⟩ a b ha hb hab
    refine ⟨a • g + b • g',hcv hg hg' ha hb hab,?_⟩
    exact funext fun i => pair_affine _ _ _ a b
  have hn : (A '' C).Nonempty :=
    ⟨_,D,(hm D).mpr ⟨hD,hlarge⟩,rfl⟩
  have hb : ∀ v ∈ A '' C, ∃ i, ε < |v i| := by
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨u,hu,hv⟩ := Set.mem_iUnion₂.mp (hS hg)
    exact ⟨⟨u,hu⟩,hv⟩
  obtain ⟨c,heq,hl⟩ := normalize_separation _ hn hc (hk.image hA) he hb
  refine ⟨S,inferInstance,U,c,fun i => i.val.property,heq,fun g hg ha => ?_⟩
  apply (hl _ ⟨g,(hm g).mpr ⟨hg,ha⟩,rfl⟩).trans_eq
  unfold A pair
  simp only [mul_sum]
  rw [mass_sum (f:=fun i x => g x * (c i * U i x))]
  refine sum_congr rfl fun i _ => ?_
  rw [← mass_smul]
  congr 1
  ext x
  ring

end Progressions.Repair
