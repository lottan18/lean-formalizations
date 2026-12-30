import FunctionFieldBourgain.ECEnergy

/-! # Kuo–Liu–Zhao Lemmas 3.1 and 3.2 on the one-dimensional shadow -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset LLWProof
open scoped Classical
variable {F ι : Type*} [Field F] [Fintype ι] {p : ℕ}
    [Fact p.Prime] [CharP F p] {r : ι → ℕ} {s t n : ℕ}

def Matches (p : ℕ) (r : ι → ℕ) (u v : Fin s → F[X]) :=
  ∀ j ∈ shadow p r, powerSum j u = powerSum j v

theorem Matches.shift {u v : Fin s → F[X]} (h : Matches p r u v) (z : F[X]) :
    Matches p r (fun i => u i + z) (fun i => v i + z) := by
  intro j hj
  have ht (x : Fin s → F[X]) :
      powerSum j (fun i => x i + z) =
        ∑ l ∈ range (j+1), powerSum l x * z^(j-l) * (j.choose l:F[X]) := by
    simpa [signedSum,powerSum] using signed_translate (fun _ => 1) x z j
  rw [ht,ht]
  apply sum_congr rfl
  intro l _
  by_cases hz : l=0
  · simp [hz,powerSum]
  by_cases hb : Below p l j
  · obtain ⟨_,i,hi⟩ := mem_shadow.mp hj
    rw [h l (mem_shadow.mpr ⟨Nat.pos_of_ne_zero hz,i,hb.trans hi⟩)]
  · rw [(CharP.cast_eq_zero_iff F[X] p _).mpr (not_not.mp hb),mul_zero,mul_zero]

theorem affine_iff (u v : Fin s → F[X]) {w : F[X]} (hw : w ≠ 0) (z : F[X]) :
    Matches p r (fun i => w*u i + z) (fun i => w*v i + z) ↔ Matches p r u v := by
  have ht (x : Fin s → F[X]) (j) :
      powerSum j (fun i => w*x i) = w^j * powerSum j x := by
    simp [powerSum,mul_pow,mul_sum]
  constructor
  · intro h
    have hg := h.shift (-z)
    simp only [add_neg_cancel_right] at hg
    intro j hj
    have he := hg j hj
    rw [ht,ht] at he
    exact mul_left_cancel₀ (pow_ne_zero j hw) he
  · intro h
    apply Matches.shift
    intro j hj
    rw [ht,ht,h j hj]

variable [Fintype F]

def widths (p : ℕ) (r : ι → ℕ) (n : ℕ) (i : ↥(shadow p r)) := i.val*n

def localSum (p : ℕ) (r : ι → ℕ) (n t : ℕ) (w z : F[X])
    (v : Frequency F (widths p r n)) :=
  ∑ x ∈ ball F t, pairing v (fun i => (w*x+z)^i.val)

/-- The unnormalized sum over frequency digits. Its right side includes
the number of frequency cells. The scale parameter t is P−cM, w is the
power of the chosen prime and z is any representative of the residue. -/
theorem lemma_3_2 (p : ℕ) [Fact p.Prime] [CharP F p] (r : ι → ℕ)
    (s : ℕ) {w : F[X]} (hw : w ≠ 0) (z : F[X])
    (hz : ∀ x ∈ ball F t, w*x+z ∈ ball F n) :
    (∑ v : Frequency F (widths p r n), ‖localSum p r n t w z v‖^(2*s)) =
      (Fintype.card F:ℝ)^(∑ i, widths p r n i) * J F p r s t := by
  let f (x : F[X]) (i : ↥(shadow p r)) := (w*x+z)^i.val
  have hf (u) (hu : u ∈ tuples F s t) (i : ↥(shadow p r)) :
      (∑ j, f (u j) i) ∈ ball F (widths p r n i) := by
    have hh : (fun j => w*u j+z) ∈ tuples F s n :=
      Fintype.mem_piFinset.mpr fun j => hz _ (Fintype.mem_piFinset.mp hu j)
    exact powerSum_mem hh (mem_shadow.mp i.2).1
  refine (moment_identity (widths p r n) t s f hf).trans ?_
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have he : (fun i => ∑ j, f (v j) i) = (fun i => ∑ j, f (u j) i) ↔ Matches p r v u := by
    rw [← affine_iff v u hw z]
    exact ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext (fun i => h _ i.2)⟩
  unfold Matches at he
  simp only [he]

end FunctionFieldBourgain.EC
