import Progressions.PETDescent
import Progressions.Margins

/-!
# Endpoint errors for all retained rows

The uniform bound for arbitrary translated products applies even when the
shifted values collide. This covers the endpoint terms at both scales of
the PET argument without requiring a pointwise bound on the divisor sum.
-/

noncomputable section
open Filter Finset Real PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
namespace Progressions.PET

variable {w u L : ℝ} {χ : ℝ → ℝ}

theorem boundary_majorant (d K : ℕ) (T : Finset ℕ)
    (hw : 0 < w) (hw' : w ≤ 1) (hu : 0 < u) (hu' : u ≤ 1)
    (hχ : ∀ t, |χ t| ≤ L) :
    ∀ᶠ h : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℕ in atTop, ∀ [NeZero (size w X)], ∀ b ∈ residues d T (modulus w X),
      Boundary K (stepLimit h (size w X)) (stepLimit (h^2) (size w X))
        (stepLimit (2*h^2) (size w X))
        (fun x : Box d (size w X) => (majorant T χ (modulus w X) u b x + 1)/2) ε := by
  have hc : ∀ᶠ h : ℕ in atTop, ∀ j ∈ Iic K,
      h + Divisor.degree d j T < 2*h^2 ∧ h^2 + Divisor.degree d j T < 2*h^2 := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    filter_upwards [eventually_gt_atTop (Divisor.degree d j T)] with h hh
    have h' : h ≤ h^2 := by
      simpa only [sq] using Nat.le_mul_of_pos_right h (show 0 < h by omega)
    omega
  filter_upwards [hc] with h hh
  intro ε he
  have hn := size_large hw hw'
  have hall : ∀ᶠ X : ℕ in atTop, ∀ j ∈ Iic K, ∀ [NeZero (size w X)],
      ∀ b ∈ residues d T (modulus w X),
        let N := size w X
        let C := log N ^ Divisor.degree d j T
        0 ≤ C ∧ 2 * stepLimit h N * C / stepLimit (2*h^2) N ≤ ε ∧
        2 * (K * stepLimit (h^2) N:ℕ) * C / stepLimit (2*h^2) N ≤ ε ∧
        ∀ a : Fin j → Box d N, average (fun x : Box d N =>
          ∏ i, (majorant T χ (modulus w X) u b (x+a i) + 1)/2) ≤ C := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 1),
      hn.eventually (Divisor.shrink (hh j hj).1 1 he),
      hn.eventually (Divisor.shrink (hh j hj).2 K he),
      Divisor.arbitrary_shifts d j T hw hw' hu hu' hχ] with X hN hcost hcost' hbound
    intro inst b hb
    refine ⟨pow_nonneg (log_nonneg (by exact_mod_cast hN.le)) _,by simpa using hcost,
      hcost',fun a => ?_⟩
    let ν := majorant (N:=size w X) T χ (modulus w X) u b
    have hν (x : Box d (size w X)) : 0 ≤ ν x :=
      majorant_nonneg (primorial_pos _) hN hu _ _
    let G (_ : Unit) (x : Box d (size w X)) := ∏ i, (ν (x+a i)+1)/2
    have hG (z : Unit) (x : Box d (size w X)) : |G z x| ≤ ∏ i, (ν (x+a i)+1) := by
      rw [show G z x = _ from rfl,abs_prod]
      refine prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => ?_)
      rw [abs_of_nonneg (by linarith [hν (x+a i)] : 0 ≤ (ν (x+a i)+1)/2)]
      linarith [hν (x+a i)]
    have ht := hbound b hb (fun _ : Unit => a) G hG
    simp only [G,average_const] at ht
    exact (le_abs_self _).trans ht
  filter_upwards [hall] with X hx
  intro inst b hb j hj
  exact ⟨_,hx j (mem_Iic.mpr hj) b hb⟩

end Progressions.PET

