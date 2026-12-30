import Progressions.Residues
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
open Finset
noncomputable section
namespace Progressions

def interior (A : Finset (Vec d)) (X W B : ℕ) : Finset (Vec d) :=
  A.filter (fun z => ∀ i, W*B ≤ z i ∧ z i + W*B < X)

def edgeCost (d X W B : ℕ) := d * (2*(W*B)+1) * (X+1)^(d-1)
def inside (A : Finset (Vec d)) (X : ℕ) : Prop := ∀ z ∈ A, ∀ i, z i ≤ X

variable {d X W B N : ℕ} {A : Finset (Vec d)}

/-- Removing a thin strip from each face loses at most the sum of the
corresponding slice cardinalities. -/
theorem trim (ha : inside A X) (W B : ℕ) :
    A.card ≤ (interior A X W B).card + edgeCost d X W B := by
  let U := Fintype.piFinset (fun _ : Fin d => range (X+1))
  let bad := range (W*B) ∪ Icc (X-W*B) X
  let S (i : Fin d) := bad.biUnion (fun n => U.filter (fun z => z i = n))
  have hb : bad.card ≤ 2*(W*B)+1 := by
    apply (card_union_le _ _).trans
    rw [card_range,Nat.card_Icc]
    omega
  have hs (i : Fin d) : (S i).card ≤ (2*(W*B)+1)*(X+1)^(d-1) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _n ∈ bad, (X+1)^(d-1) := sum_le_sum fun n _ => by
        unfold U
        rw [Fintype.card_filter_piFinset_const,card_range,Fintype.card_fin]
        split <;> simp
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hb
  have hu : A ⊆ interior A X W B ∪ univ.biUnion S := by
    intro z hz
    by_cases hin : ∀ i, W*B ≤ z i ∧ z i + W*B < X
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hin⟩)
    push Not at hin
    obtain ⟨i,hi⟩ := hin
    apply mem_union_right
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨z i,?_,?_⟩⟩
    · have h := ha z hz i
      simp only [bad,mem_union,mem_range,mem_Icc]
      omega
    · exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
        (fun j => mem_range.mpr (Nat.lt_succ_of_le (ha z hz j))),rfl⟩
  apply (card_le_card hu).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply (sum_le_sum fun i _ => hs i).trans
  simp [edgeCost,mul_assoc]

def remVec (W : ℕ) (z : Vec d) : Vec d := fun i => z i % W

def quotVec (N W : ℕ) (z : Vec d) : Box d N := fun i => ↑(z i / W)

theorem interior_div {z : Vec d} (hz : z ∈ interior A X W B) (hw : 0 < W)
    (hn : N = X/W) (i : Fin d) : B ≤ z i / W ∧ z i / W + B ≤ N := by
  obtain ⟨hl,hu⟩ := (mem_filter.mp hz).2 i
  refine ⟨(Nat.le_div_iff_mul_le hw).mpr (by rwa [mul_comm]),?_⟩
  rw [hn,Nat.le_div_iff_mul_le hw,add_mul,mul_comm B]
  exact le_trans (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _) hu.le

theorem interior_points [NeZero N] {z b : Vec d} (hz : z ∈ interior A X W B) (hw : 0 < W)
    (hn : N = X/W) (hb : 0 < B) (he : remVec W z = b) :
    quotVec N W z ∈ points A W B b N ∧ restored W b (quotVec N W z) = z := by
  classical
  have hv (i : Fin d) : (quotVec N W z i).val = z i / W := by
    have hh := (interior_div hz hw hn i).2
    exact ZMod.val_natCast_of_lt (by omega)
  have hres : restored W b (quotVec N W z) = z := by
    subst b
    funext i
    rw [restored,hv,remVec,add_comm,Nat.mod_add_div]
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,hres⟩
  · intro i
    rw [hv]
    exact interior_div hz hw hn i
  · rw [hres]
    exact (mem_filter.mp hz).1

theorem fiber_points [NeZero N] (A : Finset (Vec d)) (hw : 0 < W) (hn : N = X/W)
    (hb : 0 < B) (b : Vec d) :
    ((interior A X W B).filter fun z => remVec W z = b).card ≤
      (points A W B b N).card := by
  apply card_le_card_of_injOn (quotVec N W)
  · intro z hz
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    exact (interior_points ha hw hn hb he).1
  · intro v hv z hz he
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact (interior_points hv hw hn hb hv').2.symm.trans
      ((congrArg (restored W b) he).trans (interior_points hz hw hn hb hz').2)

def residues (d : ℕ) (H : Finset ℕ) (W : ℕ) : Finset (Vec d) :=
  Fintype.piFinset (fun _ => allowed H W)

theorem residue_of_interior {H : Finset ℕ} {ε : ℝ} {z : Vec d}
    (ha : OnSupport A H ε) (hw : 0 < W) (he : 0 < ε)
    (hW : (W:ℝ) ≤ (B:ℝ)^ε) (hz : z ∈ interior A X W B) :
    remVec W z ∈ residues d H W := by
  apply Fintype.mem_piFinset.mpr
  intro i
  refine allowed_mem.mpr ⟨Nat.mod_lt _ hw,fun p hp hpd a ha' hpa => ?_⟩
  have heq : remVec W z i ≡ z i [MOD p] := Nat.mod_mod_of_dvd _ hpd
  have hd : p ∣ z i + a := ((heq.add_right a).dvd_iff (dvd_refl p)).mp hpa
  have hu := (ha z (mem_filter.mp hz).1 i).2 p hp (hd.trans (dvd_prod_of_mem _ ha'))
  have hb : B ≤ z i := (Nat.le_mul_of_pos_left _ hw).trans ((mem_filter.mp hz).2 i).1
  have hlo := hW.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hb) he.le)
  exact (hlo.trans_lt hu).not_ge (Nat.cast_le.mpr (Nat.le_of_dvd hw hpd))

end Progressions
