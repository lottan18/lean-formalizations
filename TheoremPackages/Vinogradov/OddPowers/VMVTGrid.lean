import OddPowers.VMVTDefs
import OddPowers.VMVTMoves

/-! # A finite Fourier model of the Vinogradov mean value

The grid consists of d independent frequencies modulo M. Translating
one frequency realizes the corresponding monomial phase. -/

noncomputable section
open Finset
namespace OddPowers.VMVT
namespace Grid
variable {M p H d s X : ℕ}

abbrev Ω (d M : ℕ) := Fin d → ZMod M

variable [NeZero M]

def weight (d M : ℕ) [NeZero M] (_ : Ω d M) : ℝ := (Fintype.card (Ω d M):ℝ)⁻¹

def linear (i : ℕ) (x : Ω d M) := ∑ j, x j * (i:ZMod M)^(j.val+1)

def wave (d M : ℕ) [NeZero M] (i : ℕ) (x : Ω d M) := ZMod.stdAddChar (linear i x)

theorem wave_norm (i : ℕ) (x : Ω d M) : ‖wave d M i x‖ = 1 := by
  rw [wave,ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem wave_add (i : ℕ) (x y : Ω d M) :
    wave d M i (x+y) = wave d M i x * wave d M i y := by
  unfold wave linear
  simp only [Pi.add_apply,add_mul,sum_add_distrib,AddChar.map_add_eq_mul]

theorem standard (p d : ℕ) : Standard p d (fun j => Polynomial.X^j) := by
  intro j _
  simp

theorem rich [NeZero (p^(d*H))] (hp : p.Prime) (S : Finset ℕ) :
    Rich p d H id (weight d (p^(d*H))) (wave d (p^(d*H))) S := by
  refine ⟨fun j => Polynomial.X^j,standard _ _,?_⟩
  intro j hj r
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  let j' : Fin d := ⟨j-1,by omega⟩
  let a : Ω d (p^(d*H)) := fun t => if t=j' then r else 0
  refine ⟨Equiv.addRight a,1,norm_one,fun _ => rfl,?_⟩
  intro i _ x
  have he : linear i a = (r:ZMod (p^(d*H))) * (i:ZMod (p^(d*H)))^j := by
    unfold linear
    rw [sum_eq_single j']
    · simp [a,show j'.val+1 = j by unfold j'; dsimp; omega]
    · intro t _ ht
      simp [a,ht]
    exact fun h => (h (mem_univ _)).elim
  change wave _ _ _ (x+a) = _
  rw [wave_add,mul_comm,one_mul,phase_char hp,wave,he]
  simp

theorem weight_nonneg (x : Ω d M) : 0 ≤ weight d M x := by unfold weight; positivity

theorem weight_sum (d M : ℕ) [NeZero M] : (∑ x, weight d M x) = 1 := by
  simp [weight]

theorem blocks [NeZero (p^(d*H))] (hd : 1 ≤ d) (hx : X < p^H) :
    Blocks p d H id (weight d (p^(d*H))) (wave d (p^(d*H))) (Icc 1 X)
      (fun _ => 1) 1 := by
  intro T hT hball
  obtain ⟨u,hu⟩ := hball
  have hsub (i : ℕ) (hi : i ∈ T) : i = u := by
    have he := hu _ hi
    rwa [id_eq,Nat.mod_eq_of_lt ((mem_Icc.mp (hT hi)).2.trans_lt hx)] at he
  by_cases ht : T.Nonempty
  · obtain ⟨i,hi⟩ := ht
    have he : T = {i} := Subset.antisymm
      (fun j hj => mem_singleton.mpr ((hsub _ hj).trans (hsub _ hi).symm))
      (singleton_subset_iff.mpr hi)
    rw [he]
    simp [energy,signal,wave_norm,weight_sum,mass]
  rw [not_nonempty_iff_eq_empty.mp ht]
  have hp : power d ≠ 0 := (Nat.mul_pos hd (Nat.succ_pos d)).ne'
  simp [energy,signal,mass,zero_pow hp]

end Grid
end OddPowers.VMVT
end
