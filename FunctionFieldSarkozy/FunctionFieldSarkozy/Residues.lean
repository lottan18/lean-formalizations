import FunctionFieldSarkozy.PrimeProxy
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The denominator of a squarefree character in the local coordinates used in §§4–7. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {R : ℕ}

theorem coprime_primes : Pairwise (fun p q : primes K R => IsCoprime p.val q.val) := by
  intro p q hpq
  have hp := (mem_primes.mp p.property).2
  have hq := (mem_primes.mp q.property).2
  apply hp.1.coprime_iff_not_dvd.mpr
  intro hd
  exact hpq (Subtype.ext ((hp.1.associated_of_dvd hq.1 hd).eq_of_normalized
    hp.2.normalize_eq_self hq.2.normalize_eq_self))

theorem crt_surjective (v : (p : primes K R) → Res p) :
    ∃ f : K[X], ∀ p : primes K R, AdjoinRoot.mk p.val f = v p := by
  let I := fun p : primes K R => Ideal.span {p.val}
  have hI : Pairwise (Function.onFun IsCoprime I) :=
    fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (coprime_primes hij)
  exact Ideal.pi_quotient_surjective hI v

theorem crt_single (p : primes K R) (x : Res p) :
    ∃ f : K[X], AdjoinRoot.mk p.val f = x ∧
      ∀ q : primes K R, q ≠ p → AdjoinRoot.mk q.val f = 0 := by
  obtain ⟨f,hf⟩ := crt_surjective (Pi.single p x)
  exact ⟨f,by simpa using hf p,fun q hq => by simpa [hq] using hf q⟩

theorem combined_single (v : LocalTuple K R) (p : primes K R) (f : K[X])
    (h : ∀ q : primes K R, q ≠ p → AdjoinRoot.mk q.val f = 0) :
    combined v f = v p (AdjoinRoot.mk p.val f) := by
  rw [combined,AddChar.prod_apply]
  apply Fintype.prod_eq_single p
  intro q hq
  change v q (AdjoinRoot.mk q.val f) = 1
  rw [h q hq,AddChar.map_zero_eq_one]

theorem combined_injective : Function.Injective (combined (K:=K) (R:=R)) := by
  intro v w he
  funext p
  apply AddChar.ext
  intro x
  obtain ⟨f,hf,hq⟩ := crt_single p x
  rw [← hf,← combined_single v p f hq,he,combined_single w p f hq]

def Denominator (χ : AddChar K[X] ℂ) (r : K[X]) : Prop :=
  r.Monic ∧ ∀ s : K[X], (∀ f, χ (s*f) = 1) ↔ r ∣ s

omit [Fintype K] in
theorem denominator_unique {χ : AddChar K[X] ℂ} {r s : K[X]}
    (hr : Denominator χ r) (hs : Denominator χ s) : r = s := by
  have h1 := (hr.2 s).mp ((hs.2 s).mpr (dvd_refl _))
  have h2 := (hs.2 r).mp ((hr.2 r).mpr (dvd_refl _))
  exact (associated_of_dvd_dvd h1 h2).eq_of_normalized
    hr.1.normalize_eq_self hs.1.normalize_eq_self

theorem single_modulus (v : LocalTuple K R) (s : K[X]) (h : ∀ f, combined v (s*f) = 1)
    (p : primes K R) (hp : v p ≠ 1) : p.val ∣ s := by
  by_contra hn
  let : Fact (Irreducible p.val) := ⟨(mem_primes.mp p.property).2.1⟩
  have h0 : AdjoinRoot.mk p.val s ≠ 0 := fun he => hn (AdjoinRoot.mk_eq_zero.mp he)
  apply hp
  apply AddChar.ext
  intro x
  obtain ⟨f,hf,hq⟩ := crt_single p (x / AdjoinRoot.mk p.val s)
  have he (q : primes K R) (hh : q ≠ p) : AdjoinRoot.mk q.val (s*f) = 0 := by
    rw [map_mul,hq q hh,mul_zero]
  have hh := h f
  rw [combined_single v p _ he,map_mul,hf,mul_div_cancel₀ x h0] at hh
  exact hh

theorem denominator_combined (v : LocalTuple K R) : Denominator (combined v) (modulus v) := by
  refine ⟨modulus_monic v,?_⟩
  intro s
  constructor
  · intro h
    unfold modulus
    apply Fintype.prod_dvd_of_coprime
    · intro p q hpq
      simp only [Function.onFun]
      split
      · exact isCoprime_one_left
      split
      · exact isCoprime_one_right
      · exact coprime_primes hpq
    · intro p
      split
      · exact one_dvd _
      next hn => exact single_modulus v s h p hn
  · rintro ⟨a,rfl⟩ f
    rw [mul_assoc,combined_modulus]

end
end FunctionFieldSarkozy.Paper
