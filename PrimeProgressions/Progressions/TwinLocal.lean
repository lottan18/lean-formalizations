import Progressions.TwinSelbergDensity
import Progressions.BadPrimeLocal

/-! Equality of scalar local densities with varying site residues and
one common residue. At a prime away from W, replace x by Wx − W⁻¹.
At a prime dividing W the coprimality assumptions forbid every site. -/
open Finset PrimeLattice.IndependentBases PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Selberg
variable {α : Type} {W p : ℕ} {b : α → ℕ}

private def residuesEquiv (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun x := (x.val : ZMod p)
  invFun x := ⟨x.val,ZMod.val_lt x⟩
  left_inv x := Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt])
  right_inv x := ZMod.natCast_zmod_val _

private lemma site_change [Fact p.Prime] (hw : ¬p ∣ W) :
    ∃ e : Fin p ≃ Fin p, ∀ (x : Fin p) (h : ℤ) (b : ℕ),
      (p:ℤ) ∣ W * (x.val + h) + b ↔
        (p:ℤ) ∣ W * ((e x).val + ((W:ℤ) * h + b)) + (1:ℕ) := by
  have hW : (W : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff W p).mp hw
  let k := residuesEquiv p
  let e := k.trans ((Equiv.mulLeft₀ _ hW).trans
    ((Equiv.addRight (-(W:ZMod p)⁻¹)).trans k.symm))
  have he (x : Fin p) : ((e x).val : ZMod p) = W * (x.val:ZMod p) + -(W:ZMod p)⁻¹ := by
    change k (k.symm _) = _
    rw [k.apply_symm_apply]
    rfl
  refine ⟨e,fun x h b => ?_⟩
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    Nat.cast_one,he]
  rw [← mul_eq_zero_iff_left hW]
  apply iff_of_eq
  congr 1
  field_simp
  ring

lemma siteDensity_small (hb : ∀ i, Nat.Coprime W (b i)) (h : α → ℤ)
    (hp : p.Prime) (hw : p ∣ W) {S : Finset α} (hs : S.Nonempty) :
    siteDensity W b h p S = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i,hi⟩ := hs
  have hx (x : Fin p) : ¬∀ j ∈ S, (p:ℤ) ∣ W * (x.val + h j) + b j := by
    intro hz
    have hd := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hw) ((x.val:ℤ)+h i)
    have ht := Int.natCast_dvd_natCast.mp ((dvd_add_right hd).mp (hz i hi))
    exact hp.not_dvd_one ((hb i).gcd_eq_one ▸ Nat.dvd_gcd hw ht)
  simp only [siteDensity,if_neg (hx _),average_const]

theorem siteDensity_eq (hb : ∀ i, Nat.Coprime W (b i)) (h : α → ℤ)
    (hp : p.Prime) (S : Finset α) :
    siteDensity W b h p S = localDensity W 1 (siteShifts W b h) p S := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hw : p ∣ W
  · rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [siteDensity,localDensity]
    rw [siteDensity_small hb h hp hw hs,density_small hp hw (Nat.coprime_one_left W) _ hs]
  obtain ⟨e,he⟩ := site_change (p:=p) hw
  unfold localDensity
  rw [← average_equiv e]
  refine congrArg average (funext fun x => ?_)
  apply if_congr _ rfl rfl
  exact forall_congr' fun i => forall_congr' fun _ => he x (h i) (b i)

end Progressions.Selberg
