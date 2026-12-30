import FunctionFieldBourgain.ECProfile

/-! Mean values with one regular head and all the remaining coordinates
in one residue class. The frequency space is the same as in (2.1). -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset LLWProof Filter
open scoped Classical
variable {F ι I : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype I] {p k n m s : ℕ}
    {r : ι → ℕ} {w z : F[X]}

abbrev Cells (F : Type*) (p : ℕ) (r : ι → ℕ) (n : ℕ) := Frequency F (widths p r n)

def wave (v : Cells F p r n) (x : F[X]) := pairing v (fun i => x^i.val)
def largeSum (v : Cells F p r n) := ∑ x ∈ ball F n, wave v x
def regSum (w : F[X]) (v : Cells F p r n) :=
  ∑ x ∈ regular p r n w, pairing v (sums p r x)
def resSum (w z : F[X]) (v : Cells F p r n) :=
  ∑ u ∈ ball F (n-w.natDegree), wave v (w*u+z)
def cellMass (F : Type*) [Fintype F] (p : ℕ) (r : ι → ℕ) (n : ℕ) :=
  (Fintype.card F:ℝ)^(∑ i, widths p r n i)

lemma pairing_add {L : I → ℕ} (v : Frequency F L) (x y : I → F[X]) :
    pairing v (x+y) = pairing v x * pairing v y := by
  simp only [pairing,char,Pi.add_apply,coeff_add,mul_add,sum_add_distrib,
    AddChar.map_add_eq_mul,prod_mul_distrib]

lemma pow_wave (v : Cells F p r n) (B : Finset F[X]) (f : F[X] → F[X]) (I : Type*)
    [Fintype I] [DecidableEq I] :
    (∑ x ∈ B, wave v (f x))^Fintype.card I =
      ∑ u ∈ Fintype.piFinset (fun _ : I => B), pairing v (sums p r (f ∘ u)) := by
  have he := prod_univ_sum (fun _ : I => B) (fun _ x => wave v (f x))
  rw [prod_const,card_univ] at he
  rw [he]
  apply sum_congr rfl
  intro u _
  exact (pairing_sum v univ (fun j i => f (u j)^i.val)).symm

lemma sums_mem {x : I → F[X]} (hx : ∀ j, x j ∈ ball F n) (i : ↥(shadow p r)) :
    sums p r x i ∈ ball F (widths p r n i) := by
  rw [sums,mem_ball,← mem_degreeLT]
  apply Submodule.sum_mem
  intro j _
  rw [mem_degreeLT,← mem_ball]
  have hh : (fun _ : Fin 1 => x j) ∈ tuples F 1 n :=
    Fintype.mem_piFinset.mpr (fun _ => hx j)
  simpa only [powerSum,Fin.sum_univ_one,widths] using powerSum_mem hh (mem_shadow.mp i.property).1

lemma profile_mem (hm : w.Monic) (hn : w.natDegree ≤ n) (hz : z ∈ ball F w.natDegree)
    (a : (Keys p r → F[X]) × (Fin s → F[X]))
    (ha : a ∈ (regular p r n w) ×ˢ (tuples F s (n-w.natDegree)))
    (i : ↥(shadow p r)) :
    profile p r w z a.1 a.2 i ∈ ball F (widths p r n i) := by
  obtain ⟨hx,hu⟩ := mem_product.mp ha
  have hh := sums_mem (Fintype.mem_piFinset.mp (regular_mem.mp hx).1) i
  have ht : ∀ j, progress w z a.2 j ∈ ball F n := fun j =>
    mem_ball.mpr (deg_reassemble hm hn
      (mem_ball.mp (Fintype.mem_piFinset.mp hu j)) (mem_ball.mp hz))
  exact mem_ball.mpr ((degree_add_le _ _).trans_lt
    (max_lt (mem_ball.mp hh) (mem_ball.mp (sums_mem ht i))))

lemma local_expand (v : Cells F p r n) (w z : F[X]) (s : ℕ) :
    regSum w v * (resSum w z v)^s =
    ∑ a ∈ (regular p r n w) ×ˢ (tuples F s (n-w.natDegree)),
      pairing v (profile p r w z a.1 a.2) := by
  have he := pow_wave v (ball F (n-w.natDegree)) (fun x => w*x+z) (Fin s)
  rw [Fintype.card_fin] at he
  rw [regSum,resSum,he,sum_product,sum_mul,tuples]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  exact (pairing_add v (sums p r x) (sums p r (progress w z u))).symm

lemma full_moment [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [CharP F p] (r : ι → ℕ) (s n : ℕ) :
    (∑ v : Cells F p r n, ‖largeSum v‖^(2*s)) = cellMass F p r n * J F p r s n := by
  have hh := lemma_3_2 (n:=n) (t:=n) (F:=F) p r s one_ne_zero 0
    (fun x hx => by simpa using hx)
  simpa [localSum,largeSum,wave,cellMass,Cells] using hh

variable [Fact p.Prime] [CharP F p]

theorem regular_moment (hw : Irreducible w) (hm : w.Monic)
    (hn : w.natDegree ≤ n) (hk : 0 < height p r)
    (hN : n ≤ height p r*w.natDegree) (hz : z ∈ ball F w.natDegree) (s : ℕ) :
    (∑ v : Cells F p r n, ‖regSum w v‖^2 * ‖resSum w z v‖^(2*s)) ≤
      cellMass F p r n * ((Fintype.card F:ℝ)^(rankSize p r*n) *
        (((∏ i : Keys p r, i.val : ℕ) : ℝ) * ((Fintype.card F:ℝ)^w.natDegree)^
          (rankSize p r * height p r - weight p r) * J F p r s (n-w.natDegree))) := by
  have he := orthogonality ((regular p r n w) ×ˢ (tuples F s (n-w.natDegree)))
    (fun a => profile p r w z a.1 a.2) (profile_mem hm hn hz)
  simp only [← local_expand,norm_mul,norm_pow,mul_pow,← pow_mul,Nat.mul_comm s 2] at he
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (le_of_eq ?_) (profile_bound hw hk hN z s (n-w.natDegree))
  simp only [sum_product]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp only [eq_comm]

end FunctionFieldBourgain.EC
