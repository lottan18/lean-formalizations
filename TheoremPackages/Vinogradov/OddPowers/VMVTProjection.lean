import OddPowers.VMVTJets
import OddPowers.VMVTMoves
import OddPowers.VMVTScale

/-! Use the equations of orders 1 through l about one center and
the remaining orders about the other. The second sum changes only
by a constant of modulus one. -/
noncomputable section
open Finset
namespace OddPowers.VMVT



variable {Ω : Type} [Fintype Ω] {t : ℕ → ℕ} {w : Ω → ℝ} {f : ℕ → Ω → ℂ}
  {S T A B : Finset ℕ} {μ : ℕ → ℝ} {p d k l n m a b h H : ℕ} {E L : ℝ}


def tilt (w : Ω → ℝ) (f : ℕ → Ω → ℂ) (B : Finset ℕ) (q : ℕ) (x : Ω) :=
  w x * ‖signal f B x‖^q

lemma mix_eq : mix d l w f A B = energy l (tilt w f B (power d - power l)) f A := by
  simp only [mix,energy,tilt]
  exact sum_congr rfl fun x _ => by ring

omit [Fintype Ω] in
lemma Moves.tilted {e : ℕ → ℤ} (h : Moves p n w f (A ∪ B) e) (q : ℕ)
    (c : ℤ) (hc : ∀ i ∈ B, phase p n (e i) = phase p n c) :
    Moves p n (tilt w f B q) f A e := by
  obtain ⟨σ,u,hu,hw,hf⟩ := h
  refine ⟨σ,u,hu,?_,fun i hi => hf i (mem_union_left _ hi)⟩
  intro x
  have es : signal f B (σ x) = u * phase p n c * signal f B x := by
    unfold signal
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [hf i (mem_union_right _ hi),hc i hi]
  simp [tilt,hw,es,hu]

omit [Fintype Ω] in
lemma combine (hp : p.Prime) (hn : n ≤ d*H)
    {F : ℕ → Polynomial ℤ} (hs : ∀ j ∈ Icc 1 d, ∀ r : ℤ,
      Moves p (d*H) w f S fun i => r * (F j).eval (t i : ℤ))
    (r : ℕ → ℤ) (z : ℤ) :
    let R := ∑ j ∈ Icc 1 d, Polynomial.C (r j) * F j
    Moves p n w f S fun i => z * R.eval (t i : ℤ) := by
  have h := Moves.sum (s:=Icc 1 d) (g:=fun j i =>
    ((p:ℤ)^(d*H-n)*z*r j) * (F j).eval (t i : ℤ)) (fun j hj => hs j hj _)
  apply h.congr
  intro i hi
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,mul_assoc]
  rw [←mul_sum,←mul_sum,phase_reduce hp hn]

def digits (t : ℕ → ℕ) (p a : ℕ) (i : ℕ) := t i / p^a

lemma digits_eq {i u : ℕ} (hi : t i % p^a = u) :
    (t i : ℤ) = (u:ℤ) + (p:ℤ)^a * (digits t p a i : ℤ) := by
  unfold digits
  subst u
  exact_mod_cast (Nat.mod_add_div (t i) (p^a)).symm

omit [Fintype Ω] in
theorem project (hp : p.Prime) (hdp : d < p)
    {u v : ℕ} (hd : d = l+m) (hl : 1 ≤ l) (ha : 0 < a)
    (he : l*h+l*a ≤ (m+1)*b) (hb : (m+1)*b ≤ d*H)
    (hu : ∀ i ∈ A, t i % p^a = u) (hv : ∀ i ∈ B, t i % p^b = v)
    (huv : m = 0 ∨ (u : ZMod p) ≠ (v : ZMod p))
    (hr : Rich p d H t w f (A ∪ B)) (q : ℕ) :
    Rich p l h (digits t p a) (tilt w f B q) f A := by
  obtain ⟨F,hF,hf⟩ := hr
  have h' : m = 0 ∨ ((u : ℤ) : ZMod p) ≠ ((v : ℤ) : ZMod p) := by simpa using huv
  obtain ⟨G,hG,hg⟩ := standard_jets hp hdp hd hl hF h' ha he
  refine ⟨G,hG,?_⟩
  intro j hj z
  obtain ⟨r,er⟩ := hg j hj
  let R := ∑ i ∈ Icc 1 d, Polynomial.C (r i) * F i
  obtain ⟨ea,eb⟩ := er
  have mv : Moves p ((m+1)*b) w f (A ∪ B) (fun i => z * R.eval (t i : ℤ)) :=
    combine hp hb hf r z
  have flat (i) (hi : i ∈ B) :
      phase p ((m+1)*b) (z * R.eval (t i : ℤ)) = phase p ((m+1)*b) (z * R.eval (v:ℤ)) := by
    rw [phase_equal hp,digits_eq (hv i hi)]
    apply Int.ModEq.mul_left
    have e := (eb (digits t p b i)).add_right (R.eval (v:ℤ))
    simpa only [sub_add_cancel,zero_add,R] using e
  apply ((mv.tilted q _ flat).sub_const (z * R.eval (u:ℤ))).congr
  intro i hi
  have hle : l*h ≤ (m+1)*b := by omega
  change phase _ _ (z * R.eval (t i : ℤ) - z * R.eval (u:ℤ)) = _
  rw [←mul_sub,digits_eq (hu i hi),←phase_reduce hp hle,phase_equal hp]
  rw [mul_left_comm ((p:ℤ)^_) z]
  exact (ea (digits t p a i)).mul_left z

end OddPowers.VMVT
end

