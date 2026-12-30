import OddPowers.VMVTGrid
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Orthogonality on the frequency grid. Every pair with equal
integer moments contributes one. Congruence coincidences can only
increase the grid average. -/

noncomputable section
open Finset
namespace OddPowers.VMVT
namespace Grid
variable {M p H d s X : ℕ}
variable [NeZero M]

def packet (u : Fin s → ℕ) (x : Ω d M) := ∏ i, wave d M (u i) x

theorem packet_norm (u : Fin s → ℕ) (x : Ω d M) : ‖packet u x‖ = 1 := by
  simp [packet,norm_prod,wave_norm]

theorem packet_add (u : Fin s → ℕ) (x y : Ω d M) :
    packet u (x+y) = packet u x * packet u y := by
  simp only [packet,wave_add,prod_mul_distrib]

theorem char_sum {ι : Type} (S : Finset ι) (f : ι → ZMod M) :
    ZMod.stdAddChar (∑ i ∈ S, f i) = ∏ i ∈ S, ZMod.stdAddChar (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

theorem packet_eq {u v : Fin s → ℕ}
    (h : ∀ j ∈ Icc 1 d, moment u j = moment v j) (x : Ω d M) :
    packet u x = packet v x := by
  have e (a : Fin s → ℕ) :
      packet a x = ZMod.stdAddChar (∑ j, x j * (moment a (j.val+1) : ZMod M)) := by
    unfold packet wave
    rw [← char_sum]
    unfold linear
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    simp [moment,mul_sum]
  rw [e,e]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [h _ (mem_Icc.mpr ⟨by omega,j.isLt⟩)]

def corr (d M : ℕ) [NeZero M] (u v : Fin s → ℕ) : ℂ :=
  ∑ x : Ω d M, packet u x * star (packet v x)

theorem corr_full {u v : Fin s → ℕ} (h : ∀ x : Ω d M, packet u x * star (packet v x) = 1) :
    corr d M u v = Fintype.card (Ω d M) := by
  simp only [corr,h,sum_const,card_univ,nsmul_eq_mul,mul_one]

theorem corr_nonneg (d M : ℕ) [NeZero M] (u v : Fin s → ℕ) :
    0 ≤ (corr d M u v).re := by
  by_cases h : ∀ x : Ω d M, packet u x * star (packet v x) = 1
  · rw [corr_full h,Complex.natCast_re]
    positivity
  push Not at h
  obtain ⟨y,hy⟩ := h
  have he : packet u y * star (packet v y) * corr d M u v = corr d M u v := by
    unfold corr
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight y)]
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    change _ = packet u (x+y) * star (packet v (x+y))
    rw [packet_add,packet_add,star_mul]
    ring
  have hz := (mul_eq_zero.mp (show (packet u y * star (packet v y) - 1) *
      corr d M u v = 0 by rw [sub_mul,he,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hy)
  simp [hz]

theorem corr_eq {u v : Fin s → ℕ} (h : ∀ j ∈ Icc 1 d, moment u j = moment v j) :
    corr d M u v = Fintype.card (Ω d M) := by
  apply corr_full
  intro x
  rw [packet_eq h]
  change packet v x * (starRingEnd ℂ) (packet v x) = 1
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,packet_norm]
  simp

end Grid
end OddPowers.VMVT
end
