import FunctionFieldSarkozy.GaussProduct

/-! Evaluation of the principal character contribution in §7. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {ρ : AddChar K[X] ℂ} {r : K[X]}

def crtMap (r : K[X]) : AdjoinRoot r →+* ((p : factors r) → AdjoinRoot p.val) :=
  RingHom.pi fun p => Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (mem_filter.mp p.property).2)

theorem crtMap_mk (r f : K[X]) (p : factors r) :
    crtMap r (AdjoinRoot.mk r f) p = AdjoinRoot.mk p.val f := rfl

theorem crtMap_bijective (hr : r.Monic) (hs : Squarefree r) :
    Function.Bijective (crtMap r) := by
  have hc : Pairwise (fun p q : factors r => IsCoprime p.val q.val) := by
    intro p q hpq
    exact coprime_primes (R:=r.natDegree) (K:=K)
      (i:=⟨p.val,(mem_filter.mp p.property).1⟩)
      (j:=⟨q.val,(mem_filter.mp q.property).1⟩)
      (fun e => hpq (Subtype.ext (congrArg (fun x : primes K r.natDegree => x.val) e)))
  constructor
  · intro x y he
    obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective y
    rw [AdjoinRoot.mk_eq_mk,← factors_product hr hs,← prod_attach (factors r) (fun p => p)]
    exact Finset.prod_dvd_of_coprime (fun _ _ _ _ hij => hc hij)
      (fun p _ => AdjoinRoot.mk_eq_mk.mp (congrFun he p))
  · intro t
    let I := fun p : factors r => Ideal.span {p.val}
    have hI : Pairwise (Function.onFun IsCoprime I) :=
      fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc hij)
    obtain ⟨f,hf⟩ := Ideal.pi_quotient_surjective hI t
    exact ⟨AdjoinRoot.mk r f,funext hf⟩

theorem squarefree_principal [Fintype (AdjoinRoot r)] (h : Denominator ρ r) (hs : Squarefree r) :
    gauss (residueChar h.1 ρ) 1 = (Fintype.card (U r):ℂ) * (muOverPhi r:ℂ) := by
  let B (p : factors r) := AdjoinRoot p.val
  let _ : ∀ p : factors r, Fact (Irreducible p.val) :=
    fun p => ⟨(mem_primes.mp (mem_filter.mp p.property).1).2.1⟩
  let _ : ∀ p : factors r, Field (B p) := fun p => by
    let _ : Fact (Irreducible p.val) := ⟨(mem_primes.mp (mem_filter.mp p.property).1).2.1⟩
    exact AdjoinRoot.instField
  let _ : ∀ p : factors r, Fintype (B p) := fun p =>
    ringFinite (mem_primes.mp (mem_filter.mp p.property).1).2.2
  let e : AdjoinRoot r ≃+* ((p : factors r) → B p) :=
    RingEquiv.ofBijective _ (crtMap_bijective h.1 hs)
  let E : (AdjoinRoot r)ˣ ≃* ((p : factors r) → (B p)ˣ) :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits
  have hc : Fintype.card (U r) = ∏ p : factors r, Fintype.card (B p)ˣ :=
    (Fintype.card_congr (Additive.toMul.trans E.toEquiv)).trans Fintype.card_pi
  have hm : muOverPhi r = ∏ p : factors r, aLambda (size p.val) := by
    rw [muOverPhi,if_pos hs]
    refine Eq.trans ?_ (prod_attach (factors r) (fun p => aLambda (size p))).symm
    rw [factors,prod_filter]
    rfl
  rw [gauss_fields (primitive h) e,hc,hm,Nat.cast_prod,Complex.ofReal_prod,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  have hh : (Fintype.card (B p):ℝ) = size p.val := by
    unfold B size
    rw [Module.card_eq_pow_finrank (K:=K),
      (AdjoinRoot.powerBasis (mem_primes.mp (mem_filter.mp p.property).1).2.1.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim,Nat.cast_pow]
  have hn : 1 < Fintype.card (B p) := Fintype.one_lt_card
  have hn' : (Fintype.card (B p):ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn.ne')
  rw [Fintype.card_units,Nat.cast_sub hn.le,Nat.cast_one,← hh,aLambda]
  push_cast
  field_simp

omit [Fintype K] in
theorem has_nilpotent (hr : r.Monic) (hs : ¬Squarefree r) :
    ∃ x : AdjoinRoot r, x ≠ 0 ∧ x^2 = 0 := by
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hr.ne_zero] at hs
  push Not at hs
  obtain ⟨p,hp,u,hu⟩ := hs
  have hne : p*u ≠ 0 := fun he => hr.ne_zero (by rw [hu,mul_assoc,he,mul_zero])
  refine ⟨AdjoinRoot.mk r (p*u),?_,?_⟩
  · rw [Ne,AdjoinRoot.mk_eq_zero]
    intro hd
    obtain ⟨v,hv⟩ := hd
    have he : p*u * 1 = p*u*(p*v) := by rw [mul_one]; exact hv.trans (by rw [hu]; ring)
    exact hp.not_isUnit (isUnit_of_dvd_one ⟨v,mul_left_cancel₀ hne he⟩)
  · rw [← map_pow,AdjoinRoot.mk_eq_zero]
    exact ⟨u,by rw [hu]; ring⟩

theorem principal (K : Type*) [Field K] [Fintype K] : Principal K := by
  intro ρ r h _
  by_cases hs : Squarefree r
  · exact squarefree_principal h hs
  obtain ⟨x,hx,h0⟩ := has_nilpotent h.1 hs
  rw [gauss_nilpotent (primitive h) hx h0,muOverPhi,if_neg hs,Complex.ofReal_zero,mul_zero]

end
end FunctionFieldSarkozy.Paper.Hayes
