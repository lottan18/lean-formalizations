import Progressions.Expansion
import Progressions.Transference
open Finset PrimeLattice.IndependentBases PrimeLattice.BoxDuals
open PrimeLattice.CoherentDensification PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Axis
variable {I G U T : Type*} [Fintype I] [DecidableEq I]
  [Fintype U] [DecidableEq U] [Fintype G] [AddCommGroup G] [Fintype T]

theorem line_unique (v : U) {u : I → U} {i j : I} (hi : u ∈ line v i) (hj : u ∈ line v j) :
    i = j := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,he⟩ := mem_image.mp hj
  by_contra hn
  exact (mem_erase.mp ha).1 (by simpa [tag,base,hn] using (congrFun he i).symm)

omit [Fintype G] [AddCommGroup G] in
theorem tuple_plus (v : U) (u : I → U) (x : G) (nu : G → ℝ) (hn : ∀ y, 0 ≤ nu y) :
    0 ≤ tuple v (fun _ => 1) (fun _ _ y => nu y + 1) u x ∧
    tuple v (fun _ => 1) (fun _ _ y => nu y + 1) u x ≤ nu x + 1 := by
  simp only [tuple,ite_self,one_mul]
  have h := hn x
  by_cases hu : ∃ i, u ∈ line v i
  · obtain ⟨i,hi⟩ := hu
    rw [prod_eq_single_of_mem i (mem_univ i),if_pos hi]
    · exact ⟨by linarith,le_rfl⟩
    · intro j _ hj
      exact if_neg (fun hh => hj (line_unique v hh hi))
  · push Not at hu
    simp [hu,h]

theorem majorant_fourth (v : U) {s : T → U → G} {nu : G → ℝ} {η : ℝ}
    (hn : ∀ y, 0 ≤ nu y) (hη : η ≤ 1)
    (hu : Forms.Uniform (groupShift (I:=Fin 4) s) nu η) :
    average (fun x => rerootedDual s v (fun _ y => nu y + 1) x ^ 4) ≤
      2^Fintype.card (Fin 4 → U) * 2 := by
  have he := simultaneous v s (fun _ => 1) (fun _ : Fin 4 => fun _ y => nu y + 1)
  simp only [prod_const,card_univ,Fintype.card_fin,one_mul] at he
  rw [he]
  apply le_trans _ (Forms.plus hu hη)
  apply average_mono
  intro t
  apply average_mono
  intro x
  exact prod_le_prod (fun u _ => (tuple_plus v u _ nu hn).1)
    (fun u _ => (tuple_plus v u _ nu hn).2)

end Progressions.Axis
