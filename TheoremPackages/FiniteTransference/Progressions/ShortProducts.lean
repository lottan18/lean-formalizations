import Progressions.ShortShift
import Progressions.FormsInput

/-! Transfer a mixed correlation bound from a single short test to every
product of at most J long tests with the same fixed direction tuple. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes PrimeLattice.BoxDuals
noncomputable section
namespace Progressions.Dual
open Model
variable {d N r M R J : ℕ} [NeZero N] [NeZero M] [NeZero R]

theorem short_products (b : Fin r → Box d N) {nu D : Box d N → ℝ} {η : ℝ}
    (hRM : R ≤ M) (hnu : ∀ x, 0 ≤ nu x) (hm : mass nu ≤ 2) (hd : ∀ x, |D x| ≤ 1)
    (ho : ∀ B ∈ tests R (fun _ : Unit => b), |Model.bias nu (fun x => D x * B x)| ≤ η)
    (j : ℕ) (hj : j ≤ J) (U : Fin j → Box d N → ℝ)
    (hu : ∀ i, U i ∈ tests M (fun _ : Unit => b)) :
    |Model.bias nu (fun x => D x * ∏ i, U i x)| ≤ η + 12 * r * J * (R:ℝ) / M := by
  obtain ⟨W,hW,he⟩ := short_shift b hRM U hu
  let V := fun x => average (fun t => W t x)
  let A := fun x => D x * ∏ i, U i x
  let B := fun x => D x * V x
  let E := 4 * r * j * (R:ℝ) / M
  have hE : 0 ≤ E := by unfold E; positivity
  have hB : |bias nu B| ≤ η := by
    have hh : bias nu B = average (fun t => bias nu (fun x => D x * W t x)) := by
      unfold bias corr B V
      simp only [mass_eq_average,← average_const_mul]
      rw [average_comm]
    rw [hh]
    exact (abs_average_le_average_abs _).trans
      ((average_mono (fun t => ho _ (hW t))).trans_eq (average_const _))
  have hdiff (x : Box d N) :
      |(nu x - 1) * A x - (nu x - 1) * B x| ≤ E * (nu x + 1) := by
    unfold A B V
    rw [← mul_sub,← mul_sub,abs_mul,abs_mul,mul_comm E]
    have hn : |nu x - 1| ≤ nu x + 1 := (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hnu x),abs_one])
    apply mul_le_mul hn _ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith [hnu x])
    exact (mul_le_of_le_one_left (abs_nonneg _) (hd x)).trans (he x)
  have hAB : |bias nu A - bias nu B| ≤ E * (mass nu + 1) := by
    unfold bias corr
    rw [← mass_sub,mass_eq_average]
    refine (abs_average_le_average_abs _).trans ((average_mono hdiff).trans_eq ?_)
    rw [← mass_eq_average,mass_smul,mass_add nu (fun _ => 1),mass_const]
  have hcost : E * (mass nu + 1) ≤ 12*r*J*(R:ℝ)/M := by
    calc
      _ ≤ E * 3 := mul_le_mul_of_nonneg_left (by linarith) hE
      _ = 12*r*j*(R:ℝ)/M := by unfold E; ring
      _ ≤ _ := by gcongr
  change |bias nu A| ≤ _
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hB).1,(abs_le.mp (hAB.trans hcost)).1],
    by linarith [(abs_le.mp hB).2,(abs_le.mp (hAB.trans hcost)).2]⟩)

theorem short_orthogonal (b : Fin r → Box d N) {nu : Box d N → ℝ} {η : ℝ}
    (hRM : R ≤ M) (hnu : ∀ x, 0 ≤ nu x) (hm : mass nu ≤ 2)
    (ho : ∀ B ∈ tests R (fun _ : Unit => b), |Model.bias nu B| ≤ η) :
    Model.Orthogonal nu (tests M (fun _ : Unit => b)) J (η + 12*r*J*(R:ℝ)/M) := by
  intro j hj U hu
  simpa only [one_mul] using short_products b (D:=fun _ => 1) hRM hnu hm (fun _ => by simp)
    (η:=η) (fun B hB => by simpa only [one_mul] using ho B hB) j hj U hu

end Progressions.Dual
