import GroupIntersective.RicePartition
import GroupIntersective.RiceTaylor
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # The prime modulus input

The only finite field estimate used here is the degree less than p
case of the polynomial Weil bound. The transition from modulus p^n
to p below keeps track of the constant term separately. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace GroupIntersective.Rice

def FiniteFieldWeil : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ}, ψ ≠ 1 →
    ∀ {P : (ZMod p)[X]}, 1 ≤ P.natDegree → P.natDegree < p →
      ‖∑ x : ZMod p, ψ (P.eval x)‖ ≤
        ((P.natDegree : ℝ) - 1) * Real.sqrt (Fintype.card (ZMod p))

variable {p q t k : ℕ} {a : ℤ} {f g u : ℤ[X]}

theorem prime_weil (hw : FiniteFieldWeil) (hp : p.Prime) [NeZero p]
    (hpk : k < p) (hf : f.natDegree ≤ k) (hd : red p (derivative f) ≠ 0)
    (ha : IsCoprime a (p:ℤ)) :
    ‖full f p a‖ ≤ (k:ℝ)*Real.sqrt p := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (a:ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have h1 := ha.symm.dvd_of_dvd_mul_left (show (p:ℤ) ∣ a*1 from dvd_mul_of_dvd_left h _)
    exact hp.ne_one (Nat.dvd_one.mp (by exact_mod_cast h1 : p ∣ 1))
  let P := C (a : ZMod p) * red p f
  have hP : P.natDegree = (red p f).natDegree := natDegree_C_mul hn
  have h1 : 1 ≤ P.natDegree := by
    rw [hP]
    apply Nat.pos_of_ne_zero
    intro h0
    apply hd
    unfold red at h0
    rw [red,← derivative_map,eq_C_of_natDegree_eq_zero h0,derivative_C]
  have h2 : P.natDegree ≤ k := hP.le.trans (natDegree_map_le.trans hf)
  have hψ : (ZMod.stdAddChar (N:=p)) ≠ 1 := by
    intro h
    have hinj := ZMod.injective_stdAddChar (N:=p)
    rw [h] at hinj
    exact one_ne_zero (hinj (show (1 : AddChar (ZMod p) ℂ) 1 = (1 : AddChar (ZMod p) ℂ) 0 from rfl))
  have he : full f p a = ∑ x : ZMod p, ZMod.stdAddChar (P.eval x) := by
    apply sum_congr rfl
    intro x _
    have hu : ((f.eval x.val:ℤ):ZMod p) = (red p f).eval x := by
      have ht := eval₂_at_apply (p:=f) (Int.castRingHom (ZMod p)) (x.val:ℤ)
      simp only [← eval_map,Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
      exact ht.symm
    rw [show P.eval x = ((a*f.eval (x.val:ℤ):ℤ):ZMod p) by
          rw [Int.cast_mul,hu]; simp [P],ZMod.stdAddChar_coe,phase,character,e]
    push_cast
    congr 1
    ring
  rw [he]
  apply (hw p hψ h1 (h2.trans_lt hpk)).trans
  rw [ZMod.card]
  exact mul_le_mul_of_nonneg_right
    (by linarith [show (P.natDegree:ℝ) ≤ k by exact_mod_cast h2]) (Real.sqrt_nonneg _)

theorem rescale_full [NeZero p] [NeZero q] {D : ℕ} (he : q = D*p)
    {b : ℤ} (hf : f = C b + C (D:ℤ)*u) (a : ℤ) :
    (p:ℝ)*‖full f q a‖ = (q:ℝ)*‖full u p a‖ := by
  have hp := NeZero.pos p
  have hq := NeZero.pos q
  have hD : 0 < D := by rw [he] at hq; exact Nat.pos_of_mul_pos_right hq
  have h : full f q a = character q (a*b) * total q (phase u p a) := by
    rw [full,total,total,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [phase,phase,hf,eval_add,eval_C,eval_mul,eval_C,character,character,character,← e_add]
    congr 1
    rw [show (q:ℝ) = D*p by exact_mod_cast he]
    push_cast
    field_simp
  rw [h,norm_mul,character,e_norm,one_mul]
  have ht := congrArg (fun z : ℂ => ‖z‖) (total_reduce
    (show p ∣ q by rw [he]; exact dvd_mul_left _ _) (phase_period u p a))
  simpa only [norm_mul,Complex.norm_natCast,full] using ht

theorem base_prime (hw : FiniteFieldWeil) (hp : p.Prime) [NeZero p]
    (ho : factOrd p k = 0) (hf : f.natDegree ≤ k)
    (hd : derivative f = C ((p:ℤ)^t) * g) (hg : red p g ≠ 0)
    (ha : IsCoprime a ((p^(t+1):ℕ):ℤ)) :
    (p:ℝ)*‖full f (p^(t+1)) a‖ ≤ ((p^(t+1):ℕ):ℝ)*((k:ℝ)*Real.sqrt p) := by
  have hkp : k < p := lt_of_not_ge fun h => (factOrd_pos hp h).ne' ho
  obtain ⟨u,b,hu,hle⟩ := strip hp hf hd
  rw [ho,Nat.sub_zero,← Nat.cast_pow] at hu
  have hu' : derivative u = g := by
    rw [hu,derivative_add,derivative_C,zero_add,derivative_C_mul,Nat.cast_pow] at hd
    exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))) hd
  have ha' := ha.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr
    (show p ∣ p^(t+1) by rw [pow_succ]; exact dvd_mul_left _ _))
  rw [rescale_full (pow_succ p t) hu]
  exact mul_le_mul_of_nonneg_left (prime_weil hw hp hkp hle (by rwa [hu']) ha') (by positivity)

end GroupIntersective.Rice
