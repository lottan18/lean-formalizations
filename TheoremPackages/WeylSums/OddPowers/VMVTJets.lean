import OddPowers.VMVTJetsExpansion
import Mathlib.Tactic.Choose

/-! Two-center jet interpolation for efficient congruencing.
The standard system mod p is lifted one digit at a time. The tail
at v starts at degree m+1 and disappears modulo p^((m+1)b).
At u the jth new polynomial is multiplied by p^(ja), then the
linear combination is scaled by the remaining power of p. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace OddPowers.VMVT
namespace Jets

variable {p k l m a b h j : ℕ} {F : ℕ → Polynomial ℤ} {u v : ℤ}

lemma one_equation [Fact p.Prime] (hkp : k < p) (hk : k = l+m) (hl : 1 ≤ l)
    (hF : Standard p k F) (huv : m=0 ∨ (u : ZMod p) ≠ (v : ZMod p)) (ha : 0 < a)
    (hs : l*h+l*a ≤ (m+1)*b) (hj : j ∈ Icc 1 l) :
    ∃ G : Polynomial ℤ, Polynomial.map (Int.castRingHom (ZMod p)) G = X^j ∧
      ∃ r : ℕ → ℤ,
        let R := combination k F r
        (∀ z : ℤ, Int.ModEq ((p:ℤ)^((m+1)*b))
            (R.eval (u+(p:ℤ)^a*z)-R.eval u) ((p:ℤ)^((m+1)*b-l*h) * G.eval z)) ∧
        (∀ z : ℤ, Int.ModEq ((p:ℤ)^((m+1)*b))
            (R.eval (v+(p:ℤ)^b*z)-R.eval v) 0) := by
  obtain ⟨s,hu,hv⟩ := solve hkp hk hl hF huv ((m+1)*b)
    ((X:Polynomial ℤ)^j).coeff (fun _ => 0)
  obtain ⟨G,hG,hg⟩ := first_center ha hj hu
  let t := (m+1)*b-l*h-j*a
  have ht : t+j*a=(m+1)*b-l*h := by
    have := Nat.mul_le_mul_right a (mem_Icc.mp hj).2
    unfold t
    omega
  refine ⟨G,hG,fun i => (p:ℤ)^t*s i,?_⟩
  dsimp only
  rw [combination_scale]
  constructor
  · intro z
    rw [eval_mul,eval_mul,eval_C,eval_C,←mul_sub]
    have he := (hg z).mul_left ((p:ℤ)^t)
    rw [←mul_assoc,←pow_add,ht] at he
    exact he
  · intro z
    rw [eval_mul,eval_mul,eval_C,eval_C,←mul_sub]
    simpa only [mul_zero] using (vanish hv z).mul_left ((p:ℤ)^t)

end Jets

theorem standard_jets {p k l m a b h : ℕ} {F : ℕ → Polynomial ℤ} {u v : ℤ}
    (hp : p.Prime) (hkp : k < p) (hk : k = l+m) (hl : 1 ≤ l) (hF : Standard p k F)
    (huv : m=0 ∨ (u : ZMod p) ≠ (v : ZMod p)) (ha : 0 < a)
    (hs : l*h+l*a ≤ (m+1)*b) :
    ∃ G : ℕ → Polynomial ℤ, Standard p l G ∧
      ∀ j ∈ Icc 1 l, ∃ r : ℕ → ℤ,
        let R := ∑ i ∈ Icc 1 k, Polynomial.C (r i) * F i
        (∀ z : ℤ, Int.ModEq ((p:ℤ)^((m+1)*b))
            (R.eval (u+(p:ℤ)^a*z) - R.eval u)
            ((p:ℤ)^((m+1)*b-l*h) * (G j).eval z)) ∧
        (∀ z : ℤ, Int.ModEq ((p:ℤ)^((m+1)*b))
            (R.eval (v+(p:ℤ)^b*z) - R.eval v) 0) := by
  letI : Fact p.Prime := ⟨hp⟩
  choose! G hG hg using fun j (hj : j ∈ Icc 1 l) =>
    Jets.one_equation hkp hk hl hF huv ha hs hj
  exact ⟨G,hG,hg⟩

end OddPowers.VMVT
end
