import Progressions.SelbergMoment
import Progressions.BadPrimeProduct

/-! The collision estimate of Lott–Ponagandla §6 for the full tuple over
a rectangular set of parameters. Above the largest tuple entry, primes
can only identify sites coming from two distinct polynomials. The common
residue b cancels from every difference. -/

open Finset MvPolynomial Filter Real PrimeLattice.IndependentBases
open scoped Classical
noncomputable section
namespace Progressions.Rect
open BadPrime

variable {α σ : Type} {n J K C D k w : ℕ} {Z ε ρ : ℝ}
  {q : α → Fin 1 → MvPolynomial σ ℤ} {S : Finset α} {T : Finset ℕ}

def twinDifference (w : ℕ) (q : α → Fin 1 → MvPolynomial σ ℤ) (e : σ ≃ Fin n)
    (t : (ℕ × ℕ) × α × α) :=
  MvPolynomial.C (primorial w:ℤ) * BadPrime.difference (coordinate q e 0) t.2 +
    MvPolynomial.C ((t.1.1:ℤ) - t.1.2)

theorem twin_control (e : σ ≃ Fin n) (hq : Good D ((primorial w)^C) q)
    (hs : S.card ≤ K) (hw : 1 < w) (T : Finset ℕ) :
    Controlled (twinDifference w q e) ((T ×ˢ T) ×ˢ S.offDiag)
      w ((T.card*T.card)*(K*K)) D (C+2) := by
  let B := fun (t : (ℕ × ℕ) × α × α) (a : α) =>
    if a = t.2.1 then (t.1.1:ℤ) else (t.1.2:ℤ)
  have hc (t) := (coordinate_system e hq hs 0).adjusted_control hw (B t)
  have he (t : (ℕ × ℕ) × α × α) (ht : t.2 ∈ S.offDiag) :
      twinDifference w q e t = adjusted (primorial w) (coordinate q e 0) (B t) t.2 := by
    simp only [twinDifference,adjusted,B,ite_true,if_neg (mem_offDiag.mp ht).2.2.symm]
  constructor
  · rw [card_product,card_product]
    exact Nat.mul_le_mul_left _ (card_pairs hs)
  · intro t ht
    have hm := (mem_product.mp ht).2
    rw [he t hm]
    exact (hc t).degree _ hm
  · intro t ht
    have hm := (mem_product.mp ht).2
    rw [he t hm]
    exact (hc t).coeffs _ hm

/-- At one polynomial site the difference is the difference of the
two tuple entries. The bound here also covers an empty tuple. -/
theorem twin_site_ne {p : ℕ} (hp : T.sup id < p) (f : S → ℤ) (b : ℕ)
    (a c : ↥S × ↥T) (hne : a ≠ c)
    (hd : (p:ℤ) ∣ (f a.1 + ((b+a.2.val:ℕ):ℤ)) - (f c.1 + ((b+c.2.val:ℕ):ℤ))) :
    a.1.val ≠ c.1.val := by
  intro h
  have h' : a.1 = c.1 := Subtype.ext h
  rw [h',add_sub_add_left_eq_sub,Int.natCast_add,Int.natCast_add,add_sub_add_left_eq_sub] at hd
  have ht (i : T) : i.val < p := lt_of_le_of_lt (le_sup (f := id) i.property) hp
  have he := (Nat.modEq_iff_dvd.mpr hd).eq_of_lt_of_lt (ht c.2) (ht a.2)
  exact hne (Prod.ext h' (Subtype.ext he.symm))

def twinExceptions (w : ℕ) (Z : ℝ) (m : σ → ℕ) (q : α → Fin 1 → MvPolynomial σ ℤ)
    (S : Finset α) (T : Finset ℕ) (b : ℕ) (z : ∀ i, Fin (m i)) :=
  (BadPrime.window w Z).filter fun p => Selberg.collide p (fun a : ↥S × ↥T =>
    (primorial w:ℤ) * eval (sample m z) (q a.1.val 0) + ((b+a.2.val:ℕ):ℤ))

theorem twin_support (m : σ → ℕ) (e : σ ≃ Fin n) {U : ℝ} (hZ : Z ≤ U)
    (hT : T.sup id ≤ w) (b : ℕ) :
    Supported (M := m ∘ e.symm) (twinDifference w q e) ((T ×ˢ T) ×ˢ S.offDiag)
      (fun _ => 1) w U (fun x => twinExceptions w Z m q S T b (rearrange m e x)) := by
  intro x
  obtain ⟨z,rfl⟩ := (rearrange m e).symm.surjective x
  simp only [Equiv.apply_symm_apply]
  intro p hp
  obtain ⟨hp,a,c,hne,hd⟩ := mem_filter.mp hp
  obtain ⟨hp,hw,hz⟩ := mem_window.mp hp
  have hac := twin_site_ne (hT.trans_lt hw)
    (fun i : S => (primorial w:ℤ) * eval (sample m z) (q i.val 0)) b a c hne hd
  refine ⟨mem_window.mpr ⟨hp,hw,hz.trans hZ⟩, ((a.2.val,c.2.val),a.1.val,c.1.val),
    mem_product.mpr ⟨mem_product.mpr ⟨a.2.property,c.2.property⟩,
      mem_offDiag.mpr ⟨a.1.property,c.1.property,hac⟩⟩,?_⟩
  simp only [twinDifference,difference,coordinate,map_add,eval_mul,eval_C,map_sub,
    eval_rename,point_rearrange]
  convert hd using 1
  simp only [Int.natCast_add]
  ring


/-- The exponent and minimal side length are independent of the common
residue, the subproduct and the specific polynomial coefficients. -/
theorem eventually_twin_moment (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (T : Finset ℕ)
    (J K D C : ℕ) (hk : 0 < k) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ l : ℕ, 4*k+4 ≤ l →
    ∀ {α σ : Type} [Fintype σ] [DecidableEq σ], Fintype.card σ ≤ J →
    ∀ m : σ → ℕ, (∀ j, (stepLimit l (size ρ X)).sqrt ≤ m j) →
    ∀ q : α → Fin 1 → MvPolynomial σ ℤ, Good D ((modulus ρ X)^C) q →
    ∀ S : Finset α, S.card ≤ K → ∀ Z : ℝ, Z ≤ BadPrime.ceiling (size ρ X) → ∀ b : ℕ,
    average (fun z => exp ((k:ℝ) * Selberg.badMass (level ρ X) Z
      (fun a : ↥S × ↥T => (modulus ρ X:ℤ) * eval (sample m z) (q a.1.val 0) +
        ((b+a.2.val:ℕ):ℤ))) - 1) ≤ ε := by
  let L := (T.card*T.card)*(K*K)
  let prop (n X : ℕ) := ∀ l : ℕ, 4*k+4 ≤ l →
    ∀ M : Fin n → ℕ, (∀ j, (stepLimit l (size ρ X)).sqrt ≤ M j) →
    ∀ {ι : Type} (U : Finset ι) (Q : ι → MvPolynomial (Fin n) ℤ)
      (a : Fin n → ℤ) (E : Values M → Finset ℕ) (b : ℝ), b ≤ k →
    Controlled Q U (level ρ X) L D (C+2) →
    Supported Q U a (level ρ X) (BadPrime.ceiling (size ρ X)) E →
    average (fun x => exp (b * BadPrime.mass (E x)) - 1) ≤ ε
  have he : ∀ᶠ X : ℕ in atTop, ∀ n ∈ range (J+1), prop n X :=
    (Finset.eventually_all _).mpr fun n _ =>
      BadPrime.eventually_small hρ hρ' n L D (C+2) hk hε
  have hg := BadPrime.level_large hρ
  filter_upwards [he,hg.eventually (eventually_gt_atTop 1),
    hg.eventually (eventually_ge_atTop (T.sup id))] with X hx hw ht
  intro l hl β τ _ _ hj m hm q hq S hs Z hZ b
  let e := Fintype.equivFin τ
  rw [← average_equiv (rearrange m e)]
  exact hx (Fintype.card τ) (mem_range.mpr (Nat.lt_succ_of_le hj)) l hl (m ∘ e.symm)
    (fun i => hm (e.symm i)) _ _ _ _ _ le_rfl (twin_control e hq hs hw T)
    (twin_support m e hZ ht b)

end Progressions.Rect
