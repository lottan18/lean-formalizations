import Progressions.Clip
import Progressions.Products
open Finset
noncomputable section
namespace Progressions.Repair
open Model
variable {d N : ℕ} [NeZero N]
local notation "G" => Box d N

open Polynomial

def closeTest (a : ℝ) (D P : G → ℝ) : Prop :=
  (∀ x, |P x| ≤ 2) ∧ mass (fun x => (D x - P x)^2) ≤ 6*a

/-- A uniform finite version of bounded dual approximation. K and C are
independent of the size of the ambient group and the number of fixed tests. -/
theorem approximation {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b) :
    ∃ K : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ d N : ℕ, ∀ [NeZero N],
    ∀ (F : Set (Box d N → ℝ)) (D : Box d N → ℝ), (∀ t ∈ F, unit t) →
      unit D → detects D F a b →
        ∃ P, controlled F K C P ∧ closeTest a D P := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun x => clip (x/b)) (by unfold clip; fun_prop) a ha
  have hc : 0 ≤ cost p := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨p.natDegree,cost p+1,by linarith,?_⟩
  intro d N hN F D hF hD hd
  rcases le_total (pair D D) a with hl|hl
  · refine ⟨fun _ => 0,?_,fun x => by norm_num,?_⟩
    · intro W u hu _
      simp only [pair,mul_zero,mass_const,abs_zero]
      positivity
    · simp only [sub_zero,pow_two]
      exact hl.trans (by linarith)
  obtain ⟨ι,hι,U,c,hu,hc',hs⟩ := separate hb hD hd hl
  let T := fun x => ∑ i, c i * U i x
  have ht : unit T := combination_bound hF hu hc'
  obtain ⟨t,ht',he⟩ := clip_error hb hD hl hs
  let z := fun x => b*t*T x
  have hbt : |b*t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hb.le ht'.1),mul_comm]
    exact (le_div_iff₀ hb).mp ht'.2
  have hz (x) : |z x| ≤ 1 := by
    unfold z
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hbt).trans (ht x)
  let P := fun x => p.eval (z x)
  have he' (x) : |P x - clip (t*T x)| ≤ a := by
    have hv := (hp _ (abs_le.mp (hz x))).le
    rwa [show z x / b = t*T x by unfold z; field_simp] at hv
  refine ⟨P,?_,?_,?_⟩
  · intro W u hpos hw
    exact (polynomial_controlled hu hc' p hbt W u hpos hw).trans
      (mul_le_mul_of_nonneg_right (by linarith) hpos)
  · intro x
    have hv := abs_le.mp (he' x)
    have hw := abs_le.mp (clip_bound (t*T x))
    exact abs_le.mpr (by constructor <;> linarith)
  · have hsq (x) : (D x - P x)^2 ≤ 2*(D x-clip (t*T x))^2 + 2*a^2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (he' x) 2
      rw [sq_abs] at h
      nlinarith [sq_nonneg (D x + P x - 2*clip (t*T x))]
    apply (mass_mono hsq).trans
    rw [mass_add,mass_smul,mass_const]
    change mass (fun x => (D x - clip (t*T x))^2) ≤ 2*a at he
    nlinarith

end Progressions.Repair
