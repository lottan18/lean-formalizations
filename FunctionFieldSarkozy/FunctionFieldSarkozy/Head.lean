import FunctionFieldSarkozy.Maximum
import Mathlib.Algebra.Polynomial.Reverse

/-! Background for Pollack [15], Lemma 5. The group of leading coefficients
of monic polynomials is the subgroup of units of K[X]/X^(ℓ+1) with constant
coefficient one. We use additive notation for this multiplicative group. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {ℓ : ℕ}

abbrev Trunc (K : Type*) [Field K] (ℓ : ℕ) := AdjoinRoot ((X:K[X])^(ℓ+1))

def constant (K : Type*) [Field K] (ℓ : ℕ) : Trunc K ℓ →+* K :=
  AdjoinRoot.lift (RingHom.id K) 0 (by simp)

theorem constant_mk (f : K[X]) : constant K ℓ (AdjoinRoot.mk (X^(ℓ+1)) f) = f.coeff 0 := by
  rw [constant,AdjoinRoot.lift_mk]
  exact (coeff_zero_eq_eval_zero f).symm

def kernel (K : Type*) [Field K] (ℓ : ℕ) : Subgroup (Trunc K ℓ)ˣ :=
  (Units.map (constant K ℓ).toMonoidHom).ker

abbrev Head (K : Type*) [Field K] (ℓ : ℕ) := Additive (kernel K ℓ)

theorem head_unit (ℓ : ℕ) {f : K[X]} (hf : f.coeff 0 = 1) :
    IsUnit (AdjoinRoot.mk (X^(ℓ+1)) f) := by
  have hd : X ∣ f-1 := X_dvd_iff.mpr (by simp [hf])
  have hn : IsNilpotent (AdjoinRoot.mk (X^(ℓ+1)) (f-1)) := by
    refine ⟨ℓ+1,?_⟩
    rw [← map_pow,AdjoinRoot.mk_eq_zero]
    exact pow_dvd_pow_of_dvd hd _
  simpa only [map_sub,map_one,sub_add_cancel] using hn.isUnit_add_one

def top (ℓ : ℕ) (f : K[X]) (hf : f.coeff 0 = 1) : Head K ℓ :=
  Additive.ofMul ⟨(head_unit ℓ hf).unit,by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    exact (constant_mk f).trans hf⟩

theorem top_eq {f g : K[X]} {hf : f.coeff 0 = 1} {hg : g.coeff 0 = 1} :
    top ℓ f hf = top ℓ g hg ↔ ∀ i : Fin ℓ, f.coeff (i.val+1) = g.coeff (i.val+1) := by
  constructor
  · intro h i
    have he : AdjoinRoot.mk (X^(ℓ+1)) f = AdjoinRoot.mk (X^(ℓ+1)) g :=
      congrArg (fun u : Head K ℓ => u.toMul.val.val) h
    apply sub_eq_zero.mp
    rw [← coeff_sub]
    exact X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp he) _ (by omega)
  · intro h
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    apply AdjoinRoot.mk_eq_mk.mpr
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub,sub_eq_zero]
    cases i with
    | zero => exact hf.trans hg.symm
    | succ i => exact h ⟨i,by omega⟩

def poly (c : Fin ℓ → K) := ((degreeLTEquiv K ℓ).symm c).val

theorem poly_coeff (c : Fin ℓ → K) (i : Fin ℓ) : (poly c).coeff i = c i :=
  congrFun ((degreeLTEquiv K _).apply_symm_apply c) i

def encode (c : Fin ℓ → K) := top ℓ (1+X*poly c) (by simp)

theorem encode_eq {f : K[X]} {hf : f.coeff 0 = 1} {c : Fin ℓ → K} :
    encode c = top ℓ f hf ↔ ∀ i : Fin ℓ, c i = f.coeff (i.val+1) := by
  simp only [encode,top_eq,coeff_add,coeff_one,coeff_X_mul,poly_coeff,Nat.succ_ne_zero,
    if_false,zero_add]

theorem encode_bijective : Function.Bijective (encode (K:=K) (ℓ:=ℓ)) := by
  constructor
  · intro c d h
    have he := encode_eq.mp (show encode c = top ℓ (1+X*poly d) _ from h)
    exact funext fun i => by simpa [coeff_X_mul,poly_coeff,coeff_one] using he i
  · intro u
    obtain ⟨f,hf⟩ := AdjoinRoot.mk_surjective u.toMul.val.val
    have hc : f.coeff 0 = 1 := by
      rw [← constant_mk (ℓ:=ℓ) f,hf]
      exact congrArg Units.val (MonoidHom.mem_ker.mp u.toMul.property)
    refine ⟨fun i => f.coeff (i.val+1),((encode_eq (hf:=hc) (ℓ:=ℓ)).mpr fun _ => rfl).trans ?_⟩
    exact Additive.toMul.injective (Subtype.ext (Units.ext hf))

def coordinates (K : Type*) [Field K] (ℓ : ℕ) : (Fin ℓ → K) ≃ Head K ℓ :=
  Equiv.ofBijective encode encode_bijective

instance headFintype [Fintype K] : Fintype (Head K ℓ) :=
  Fintype.ofEquiv _ (coordinates K ℓ)

theorem head_card (K : Type*) [Field K] [Fintype K] (ℓ : ℕ) :
    Fintype.card (Head K ℓ) = Fintype.card K ^ ℓ := by
  rw [← Fintype.card_congr (coordinates K ℓ),Fintype.card_fun,Fintype.card_fin]

def leading (ℓ : ℕ) {f : K[X]} (hf : f.Monic) : Head K ℓ :=
  top ℓ f.reverse ((coeff_zero_reverse f).trans hf.leadingCoeff)

theorem leading_mul (ℓ : ℕ) {f g : K[X]} (hf : f.Monic) (hg : g.Monic) :
    leading ℓ (hf.mul hg) = leading ℓ hf + leading ℓ hg := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  change AdjoinRoot.mk (X^(ℓ+1)) (f*g).reverse = _ * _
  rw [reverse_mul,map_mul]
  · rfl
  · simp [hf.leadingCoeff,hg.leadingCoeff]

end
end FunctionFieldSarkozy.Paper.Hayes
