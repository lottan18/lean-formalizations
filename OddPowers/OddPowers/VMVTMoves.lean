import OddPowers.VMVTBase
import Mathlib.Tactic.FieldSimp

/-! The symmetries used to lower the degree. -/
noncomputable section
open Finset
namespace OddPowers.VMVT

variable {Ω : Type} {t : ℕ → ℕ} {w : Ω → ℝ} {f : ℕ → Ω → ℂ}
  {S T A B : Finset ℕ} {μ : ℕ → ℝ} {p d k l n m a b h H : ℕ} {E L : ℝ}

variable {e e' : ℕ → ℤ}

@[simp] theorem phase_zero (p n : ℕ) : phase p n 0 = 1 := by simp [phase]

lemma phase_add (p n : ℕ) (r s : ℤ) :
    phase p n (r+s) = phase p n r * phase p n s := by
  simp only [phase,Int.cast_add,mul_add,add_div,Complex.exp_add]

@[simp] lemma phase_norm (p n : ℕ) (r : ℤ) : ‖phase p n r‖ = 1 := by
  have E : phase p n r =
      Complex.exp ((↑((2:ℝ)*Real.pi*r/(p:ℝ)^n) : ℂ)*Complex.I) := by
    simp only [phase,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_intCast,Complex.ofReal_natCast,Complex.ofReal_ofNat]
    ring
  rw [E,Complex.norm_exp_ofReal_mul_I]

lemma phase_char (_hp : p.Prime) (n : ℕ) (r : ℤ) [NeZero (p^n)] :
    phase p n r = ZMod.stdAddChar (r : ZMod (p^n)) := by
  rw [ZMod.stdAddChar_coe,phase,Nat.cast_pow]

lemma phase_equal (hp : p.Prime) (n : ℕ) {r s : ℤ} :
    phase p n r = phase p n s ↔ Int.ModEq ((p:ℤ)^n) r s := by
  letI : NeZero (p^n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [phase_char hp,phase_char hp,ZMod.injective_stdAddChar.eq_iff,
    ZMod.intCast_eq_intCast_iff,Nat.cast_pow]

lemma phase_reduce (hp : p.Prime) (h : m ≤ n) (r : ℤ) :
    phase p n ((p:ℤ)^(n-m) * r) = phase p m r := by
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold phase
  push_cast
  have he : (p:ℂ)^n = (p:ℂ)^(n-m) * (p:ℂ)^m := by rw [← pow_add,Nat.sub_add_cancel h]
  rw [he]
  field_simp

theorem Moves.add (h : Moves p n w f S e) (h' : Moves p n w f S e') :
    Moves p n w f S (fun i => e i + e' i) := by
  obtain ⟨σ,u,hu,hw,hf⟩ := h
  obtain ⟨τ,v,hv,hw',hf'⟩ := h'
  refine ⟨σ.trans τ,u*v,by simp [hu,hv],fun x => (hw' _).trans (hw x),?_⟩
  intro i hi x
  rw [Equiv.trans_apply,hf' i hi,hf i hi,phase_add]
  ring

theorem Moves.sum {s : Finset ℕ} {g : ℕ → ℕ → ℤ}
    (h : ∀ j ∈ s, Moves p n w f S (g j)) :
    Moves p n w f S (fun i => ∑ j ∈ s, g j i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,1,norm_one,fun x => rfl,by simp⟩
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    simp only [forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem Moves.congr (h : Moves p n w f S e)
    (he : ∀ i ∈ S, phase p n (e i) = phase p m (e' i)) :
    Moves p m w f S e' := by
  obtain ⟨σ,u,hu,hw,hf⟩ := h
  exact ⟨σ,u,hu,hw,fun i hi x => by rw [hf i hi,he i hi]⟩

theorem Moves.sub_const (h : Moves p n w f S e) (r : ℤ) :
    Moves p n w f S (fun i => e i - r) := by
  obtain ⟨σ,u,hu,hw,hf⟩ := h
  refine ⟨σ,u * phase p n r,by simp [hu],hw,?_⟩
  intro i hi x
  rw [hf i hi,mul_assoc u (phase p n r),←phase_add,add_sub_cancel]

theorem Rich.mono (h : Rich p d H t w f S) (hT : T ⊆ S) :
    Rich p d H t w f T := by
  obtain ⟨F,hF,hh⟩ := h
  refine ⟨F,hF,?_⟩
  intro j hj r
  obtain ⟨σ,u,hu,hw,hf⟩ := hh j hj r
  exact ⟨σ,u,hu,hw,fun i hi => hf i (hT hi)⟩

end OddPowers.VMVT
end

