import GroupIntersective.RiceTwist
import GroupIntersective.ResidueFourier

/-! # Arithmetic progressions in the Weyl estimate

The additive expansion of one residue class has total coefficient
mass one. This keeps the leading coefficient fixed.
-/
noncomputable section
namespace GroupIntersective.Rice
open Finset Polynomial Real GroupIntersective.Sieve
open scoped Classical
variable {f : ℤ[X]} {N θ L U : ℝ}

theorem twist_class (h : Twists f N θ L) {q : ℕ} [NeZero q] (t : ZMod q) :
    ‖∑ n ∈ Icc 1 ⌊N⌋ with ((n:ℤ):ZMod q) = t, wave f θ n‖ ≤ L := by
  let I := Icc 1 ⌊N⌋
  let x := fun a : ℕ => (a:ℝ)/q
  have he : (q:ℂ)*(∑ n ∈ I with ((n:ℤ):ZMod q) = t, wave f θ n) =
      ∑ a ∈ range q, (∑ n ∈ I, wave f θ n * e (x a*n)) * e (-x a*t.val) := by
    simp_rw [sum_mul]
    rw [sum_comm,sum_filter,mul_sum]
    apply sum_congr rfl
    intro n _
    have hx (a : ℕ) : wave f θ n * e (x a*n) * e (-x a*t.val) =
        wave f θ n * e (a*((↑(n-(t.val:ℤ)):ℝ)/q)) := by
      rw [mul_assoc,← e_add]
      congr 2
      unfold x
      push_cast
      ring
    rw [sum_congr rfl (fun a _ => hx a),← mul_sum,character_sum]
    simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,sub_eq_zero]
    split <;> simp [mul_comm]
  apply (mul_le_mul_iff_of_pos_left (show (0:ℝ) < q by exact_mod_cast NeZero.pos q)).mp
  rw [← Complex.norm_natCast q,← norm_mul,he,Complex.norm_natCast]
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s:=range q)
    (fun a _ => show ‖(∑ n ∈ I, wave f θ n * e (x a*n)) * e (-x a*t.val)‖ ≤ L by
      rw [norm_mul,e_norm,mul_one]
      exact h _)

theorem twist_classes (h : Twists f N θ L) (hL : 0 ≤ L) {q : ℕ} [NeZero q]
    (T : Finset (ZMod q)) :
    ‖∑ n ∈ Icc 1 ⌊N⌋ with ((n:ℤ):ZMod q) ∈ T, wave f θ n‖ ≤ q*L := by
  let S := (Icc 1 ⌊N⌋).filter (fun n : ℤ => ((n:ℤ):ZMod q) ∈ T)
  have hm : ∀ n ∈ S, ((n:ℤ):ZMod q) ∈ T := fun _ hn => (mem_filter.mp hn).2
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=T) (g:=fun n : ℤ => ((n:ℤ):ZMod q)) hm]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => L) (fun t ht => ?_)).trans
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _ |>.trans_eq (ZMod.card _))) hL
  have he : S.filter (fun n => ((n:ℤ):ZMod q) = t) =
      (Icc 1 ⌊N⌋).filter (fun n : ℤ => ((n:ℤ):ZMod q) = t) := by
    ext n
    simp only [S,mem_filter]
    grind
  rw [he]
  exact twist_class h t

def modulus (f : ℤ[X]) (d : ℕ) := ∏ p ∈ d.primeFactors, p^gamma f p

theorem modulus_pos (f : ℤ[X]) (d : ℕ) : 0 < modulus f d :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem modulus_le {h : ℤ[X]} (hi : IsIntersective h) (hk : 2 ≤ h.natDegree) :
    ∃ B : ℕ, 0 < B ∧ ∀ ℓ : ℕ, 0 < ℓ → ∀ d : ℕ, Squarefree d →
      modulus (auxiliary hi ℓ) d ≤ B*d := by
  obtain ⟨B,hB,hall⟩ := equation_7_1 hi hk
  refine ⟨B,hB,fun ℓ hℓ d hd => ?_⟩
  let f := auxiliary hi ℓ
  have he : modulus f d = (∏ p ∈ d.primeFactors, p^(gamma f p-1)) * d := by
    calc
      _ = ∏ p ∈ d.primeFactors, p^(gamma f p-1)*p := prod_congr rfl fun p _ => by
        rw [← pow_succ,Nat.sub_add_cancel (gamma_pos f p)]
      _ = _ := by rw [prod_mul_distrib,Nat.prod_primeFactors_of_squarefree hd]
  exact he.le.trans (Nat.mul_le_mul_right _ (hall ℓ hℓ _ fun _ hp => Nat.prime_of_mem_primeFactors hp))

theorem joint_twists (hc : Complete f U 1) (h : Twists f N θ L) (hL : 0 ≤ L) (d : ℕ) :
    ‖∑ n ∈ Icc 1 ⌊N⌋ with joint (E f U 1 0) d n, wave f θ n‖ ≤ modulus f d * L := by
  obtain ⟨T,_,hT⟩ := forbidden_classes hc 0 (s:=d.primeFactors)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  let : NeZero (modulus f d) := ⟨(modulus_pos _ _).ne'⟩
  have he : joint (E f U 1 0) d = fun n : ℤ => (n:ZMod (modulus f d)) ∈ T :=
    funext fun n => propext (hT n).symm
  apply le_trans _ (twist_classes (q:=modulus f d) h hL T)
  apply le_of_eq
  congr 2
  ext n
  simp only [mem_filter,he]
  rfl

end GroupIntersective.Rice
