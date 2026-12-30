import Progressions.SelbergShifts
import Progressions.BadPrimeFactors

/-!
# One exceptional-prime set for all coordinates in (2.8)

Take the union of the collision sets in Lemma 2.1 over every coordinate.
It is supported on at most d K² nonzero polynomial differences. Keeping
the finite cutoff includes the parameters where a difference vanishes
over the integers. All estimates are uniform over side lengths and samples.
-/

open Finset MvPolynomial Filter Real PrimeLattice.IndependentBases
open scoped Classical
noncomputable section
namespace Progressions.Rect
open BadPrime

variable {α σ : Type} {n d J K C D k w : ℕ} {Z ε ρ : ℝ}

def shifts (m : σ → ℕ) (q : α → Fin d → MvPolynomial σ ℤ) (S : Finset α)
    (z : ∀ i, Fin (m i)) (i : Fin d) (a : S) : ℤ :=
  eval (sample m z) (q a.val i)

def exceptions (w : ℕ) (Z : ℝ) (m : σ → ℕ) (q : α → Fin d → MvPolynomial σ ℤ)
    (S : Finset α) (z : ∀ i, Fin (m i)) :=
  (BadPrime.window w Z).filter fun p => ∃ i, Selberg.collide p (shifts m q S z i)

def coordinate (q : α → Fin d → MvPolynomial σ ℤ) (e : σ ≃ Fin n)
    (i : Fin d) (a : α) := rename e (q a i)

def differences (q : α → Fin d → MvPolynomial σ ℤ) (e : σ ≃ Fin n) (t : Fin d × α × α) :=
  BadPrime.difference (coordinate q e t.1) t.2

theorem coordinate_system {q : α → Fin d → MvPolynomial σ ℤ}
    {S : Finset α} (e : σ ≃ Fin n) (hq : Good D ((primorial w)^C) q)
    (hs : S.card ≤ K) (i : Fin d) :
    BadPrime.System (coordinate q e i) S (primorial w) K D C := by
  refine ⟨hs, fun a _ => ((hq.bound a i).rename e.injective).degree,?_,?_⟩
  · intro a _ r
    rw [← Int.ofNat_le,Int.natCast_natAbs]
    exact ((hq.bound a i).rename e.injective).coeff r
  intro a _ b _ hne
  by_contra! h
  have hz := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
  apply hq.varies hne i (MvPolynomial.coeff 0 (coordinate q e i a - coordinate q e i b))
  apply rename_injective e e.injective
  rw [map_sub,rename_C]
  exact hz

theorem difference_control {q : α → Fin d → MvPolynomial σ ℤ}
    {S : Finset α} (e : σ ≃ Fin n) (hq : Good D ((primorial w)^C) q)
    (hs : S.card ≤ K) (hw : 1 < w) :
    Controlled (differences q e) (univ ×ˢ S.offDiag) w (d*(K*K)) D (C+1) := by
  have hc (i : Fin d) := (coordinate_system e hq hs i).differences hw
  refine ⟨?_,fun t ht => (hc t.1).degree _ (mem_product.mp ht).2,
    fun t ht => (hc t.1).coeffs _ (mem_product.mp ht).2⟩
  rw [card_product,card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (card_pairs hs)

def rearrange (m : σ → ℕ) (e : σ ≃ Fin n) :
    Values (m ∘ e.symm) ≃ (∀ i, Fin (m i)) :=
  Equiv.piCongrLeft (fun i => Fin (m i)) e.symm

theorem point_rearrange (m : σ → ℕ) (e : σ ≃ Fin n) (z : ∀ i, Fin (m i)) :
    point (fun _ => 1) ((rearrange m e).symm z) ∘ e = sample m z := by
  funext i
  change 1 + ((z (e.symm (e i))).val:ℤ) = (z i).val + (1:ℤ)
  rw [e.symm_apply_apply, add_comm]

theorem exception_support {q : α → Fin d → MvPolynomial σ ℤ} {S : Finset α}
    (m : σ → ℕ) (e : σ ≃ Fin n) {U : ℝ} (hZ : Z ≤ U) :
    Supported (M := m ∘ e.symm) (differences q e) (univ ×ˢ S.offDiag)
      (fun _ => 1) w U (fun x => exceptions w Z m q S (rearrange m e x)) := by
  intro x
  obtain ⟨z,rfl⟩ := (rearrange m e).symm.surjective x
  simp only [Equiv.apply_symm_apply]
  intro p hp
  obtain ⟨hp,i,a,b,hab,hd⟩ := mem_filter.mp hp
  obtain ⟨hp,hw,hz⟩ := mem_window.mp hp
  refine ⟨mem_window.mpr ⟨hp,hw,hz.trans hZ⟩, (i,a.val,b.val),
    mem_product.mpr ⟨mem_univ _,mem_offDiag.mpr ⟨a.property,b.property,
      fun he => hab (Subtype.ext he)⟩⟩,?_⟩
  simp only [differences,difference,coordinate,map_sub,eval_rename,point_rearrange]
  exact hd


theorem eventually_exceptions (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (d J K D C : ℕ)
    (hk : 0 < k) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ l : ℕ, 4*k+4 ≤ l →
    ∀ {α σ : Type} [Fintype σ] [DecidableEq σ], Fintype.card σ ≤ J →
    ∀ m : σ → ℕ, (∀ j, (stepLimit l (size ρ X)).sqrt ≤ m j) →
    ∀ q : α → Fin d → MvPolynomial σ ℤ, Good D ((modulus ρ X)^C) q →
    ∀ S : Finset α, S.card ≤ K → ∀ Z : ℝ, Z ≤ BadPrime.ceiling (size ρ X) →
    average (fun z => exp ((k:ℝ) * BadPrime.mass (exceptions (level ρ X) Z m q S z)) - 1) ≤ ε := by
  let prop (n X : ℕ) := ∀ l : ℕ, 4*k+4 ≤ l →
    ∀ M : Fin n → ℕ, (∀ j, (stepLimit l (size ρ X)).sqrt ≤ M j) →
    ∀ {ι : Type} (U : Finset ι) (Q : ι → MvPolynomial (Fin n) ℤ)
      (a : Fin n → ℤ) (E : Values M → Finset ℕ) (b : ℝ), b ≤ k →
    Controlled Q U (level ρ X) (d*(K*K)) D (C+1) →
    Supported Q U a (level ρ X) (BadPrime.ceiling (size ρ X)) E →
    average (fun x => exp (b * BadPrime.mass (E x)) - 1) ≤ ε
  have he : ∀ᶠ X : ℕ in atTop, ∀ n ∈ range (J+1), prop n X :=
    (Finset.eventually_all _).mpr fun n _ =>
      BadPrime.eventually_small hρ hρ' n (d*(K*K)) D (C+1) hk hε
  filter_upwards [he, (BadPrime.level_large hρ).eventually (eventually_gt_atTop 1)]
    with X hx hw
  intro l hl β τ _ _ hj m hm q hq S hs Z hZ
  let e := Fintype.equivFin τ
  rw [← average_equiv (rearrange m e)]
  exact hx (Fintype.card τ) (mem_range.mpr (Nat.lt_succ_of_le hj)) l hl (m ∘ e.symm)
    (fun i => hm (e.symm i)) _ _ _ _ _ le_rfl (difference_control e hq hs hw)
    (exception_support m e hZ)

end Progressions.Rect
