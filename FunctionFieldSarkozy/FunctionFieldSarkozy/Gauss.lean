import FunctionFieldSarkozy.Pollack

/-! The character orthogonality calculation for the second case of Theorem F.
We use additive notation for the finite group of units of the residue ring. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K] {n : ℕ} {ρ : AddChar K[X] ℂ} {r : K[X]}

@[instance_reducible] def ringFinite (hr : r.Monic) : Fintype (AdjoinRoot r) := by
  let : Module.Finite K (AdjoinRoot r) := hr.finite_adjoinRoot
  let : Finite (AdjoinRoot r) := Module.finite_of_finite K
  exact Fintype.ofFinite _

abbrev U (r : K[X]) := Additive (AdjoinRoot r)ˣ

def residueChar (hr : r.Monic) (ρ : AddChar K[X] ℂ) :=
  (ρ⁻¹).compAddMonoidHom (AdjoinRoot.modByMonicHom hr).toAddMonoidHom

omit [Fintype K] in
theorem residueChar_mk (h : Denominator ρ r) (f : K[X]) :
    residueChar h.1 ρ (AdjoinRoot.mk r f) = ρ⁻¹ f := by
  let g := AdjoinRoot.modByMonicHom h.1 (AdjoinRoot.mk r f)
  have he : r ∣ g - f := AdjoinRoot.mk_eq_mk.mp (AdjoinRoot.mk_leftInverse h.1 _)
  have hp : Period r ρ := (h.2 r).mpr (dvd_refl _)
  have hh : ρ⁻¹ (g-f) = 1 := by
    obtain ⟨t,ht⟩ := he
    rw [ht,hp.inv]
  change ρ⁻¹ g = _
  rw [← sub_add_cancel g f,AddChar.map_add_eq_mul,hh,one_mul]

def gauss {A : Type*} [CommRing A] [Fintype A] (θ : AddChar A ℂ)
    (ν : AddChar (Additive Aˣ) ℂ) : ℂ :=
  ∑ u : Additive Aˣ, θ u.toMul.val * ν (-u)

theorem invert {A : Type*} [CommRing A] [Fintype A] (θ : AddChar A ℂ) (u : Additive Aˣ) :
    ∑ ν, gauss θ ν * ν u = (Fintype.card (Additive Aˣ):ℂ) * θ u.toMul.val := by
  simp only [gauss,sum_mul,mul_assoc,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum,AddChar.sum_apply_eq_ite,neg_add_eq_zero,mul_ite,mul_zero]
  simp [mul_comm,eq_comm]

def unitsAt (r : K[X]) (n : ℕ) :=
  (irreducibles K n).filter (fun f => IsUnit (AdjoinRoot.mk r f))

def unitOf {p : K[X]} (hp : p ∈ unitsAt r n) : U r :=
  Additive.ofMul (mem_filter.mp hp).2.unit

def psi (n : ℕ) (ν : AddChar (U r) ℂ) : ℂ :=
  ∑ p ∈ (unitsAt r n).attach, (n:ℂ) * ν (unitOf p.property)

theorem psi_one (n : ℕ) (r : K[X]) :
    psi n (1 : AddChar (U r) ℂ) = (n:ℂ) * (unitsAt r n).card := by
  simp [psi,mul_comm]

theorem decompose [Fintype (AdjoinRoot r)] (h : Denominator ρ r) (n : ℕ) :
    ∑ ν : AddChar (U r) ℂ, gauss (residueChar h.1 ρ) ν * psi n ν =
      (Fintype.card (U r):ℂ) * ((n:ℂ) * ∑ p ∈ unitsAt r n, ρ⁻¹ p) := by
  rw [← sum_attach (unitsAt r n) (fun p => ρ⁻¹ p)]
  simp only [psi,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_left_comm _ (n:ℂ),← mul_sum]
  rw [invert]
  rw [show (unitOf p.property).toMul.val = AdjoinRoot.mk r p.val from rfl,residueChar_mk h]

omit [Fintype K] in
theorem nonunit_dvd {p : K[X]} (hp : Irreducible p) (h : ¬ IsUnit (AdjoinRoot.mk r p)) :
    p ∣ r := by
  by_contra hn
  obtain ⟨a,b,he⟩ := hp.coprime_iff_not_dvd.mpr hn
  have hh := congrArg (AdjoinRoot.mk r) he
  rw [map_add,map_mul,map_mul,AdjoinRoot.mk_self,mul_zero,add_zero,map_one] at hh
  exact h (isUnit_of_dvd_one (Dvd.intro_left _ hh))

theorem bad_mass (hr : r.Monic) (n : ℕ) :
    n * ((irreducibles K n) \ (unitsAt r n)).card ≤ r.natDegree := by
  let S := (irreducibles K n) \ unitsAt r n
  have hp (p) (h : p ∈ S) := mem_filter.mp (mem_sdiff.mp h).1
  have hd : (∏ p ∈ S, p) ∣ r := by
    refine Finset.prod_dvd_of_coprime (fun a ha b hb hab => ?_) (fun p h => ?_)
    · exact coprime_primes (R:=n) (K:=K) (i:=⟨a,(hp a ha).1⟩) (j:=⟨b,(hp b hb).1⟩)
        (fun e => hab (congrArg Subtype.val e))
    · exact nonunit_dvd (mem_primes.mp (hp p h).1).2.1
        (fun he => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,he⟩))
  have hh := natDegree_le_of_dvd hd hr.ne_zero
  rw [natDegree_prod _ _ (fun p h => (mem_primes.mp (hp p h).1).2.1.ne_zero),
    sum_congr rfl (fun p h => (hp p h).2),sum_const,smul_eq_mul,mul_comm] at hh
  exact hh

end
end FunctionFieldSarkozy.Paper.Hayes
