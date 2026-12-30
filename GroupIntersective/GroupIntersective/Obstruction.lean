import GroupIntersective.Sieve
import GroupIntersective.Positive

/-! Independent consistency check for the second local root-count
assertion just before the definition of W in §6, version 2.
The file is independent of the proofs in GroupIntersective.lean. -/
noncomputable section
open Polynomial Finset
namespace GroupIntersective.Extras

def quartic : ℤ[X] := X^4 + 8*X^3 + 22*X^2 + 24*X

theorem quartic_derivative : derivative quartic = 4 * (X+1) * (X+2) * (X+3) := by
  simp [quartic,derivative_mul,derivative_pow]
  ring

theorem quartic_intersective : IsIntersective quartic := by
  intro q hq
  have hpos : 0 < (q:ℤ) := by exact_mod_cast hq
  refine ⟨q,?_,?_⟩
  · simp [quartic]
    positivity
  · simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_ofNat]
    refine ⟨(q:ℤ)^3 + 8*(q:ℤ)^2 + 22*(q:ℤ) + 24,?_⟩
    ring

theorem quartic_positive : PositiveShape quartic := by
  intro t ht
  rw [quartic_derivative]
  simp [quartic,derivative_mul,_root_.map_ofNat]
  exact ⟨by positivity,by positivity,by positivity⟩

theorem quartic_degree : quartic.natDegree = 4 := by
  have h1 : (8*X^3 + 22*X^2 + 24*X : ℤ[X]).natDegree < 4 := by
    compute_degree!
  rw [quartic,add_assoc,add_assoc,← add_assoc (8*X^3 : ℤ[X])]
  rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using h1),natDegree_X_pow]

theorem quartic_gamma : gamma quartic 2 = 4 := by
  have hv : ¬ zeroMod (2^4) (derivative quartic) := by
    intro hh
    have hn := hh 0
    norm_num [quartic_derivative] at hn
  have hu : zeroMod (2^3) (derivative quartic) := by
    intro n
    simp only [quartic_derivative,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
    have h2 : 2 ∣ n + 1 ∨ 2 ∣ n + 2 := by omega
    rcases h2 with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [hk]
      refine ⟨k * (n+2) * (n+3),?_⟩
      norm_num
      ring
    · rw [hk]
      refine ⟨(n+1)*k*(n+3),?_⟩
      norm_num
      ring
  have hlo := gamma_spec (f:=quartic) (by rw [quartic_degree]; decide) Nat.prime_two
  have he : gamma quartic 2 ≤ 4 := le_of_not_gt fun hh => hv (gamma_min hh)
  apply le_antisymm he
  by_contra! hlt
  apply hlo
  intro n
  exact dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ (show gamma quartic 2 ≤ 3 by omega))) (hu n)

theorem quartic_count : j quartic 2 = 12 := by
  have hc : (rootsMod (derivative quartic) 16).card = 12 := by
    simp only [rootsMod,quartic_derivative,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_X,Polynomial.map_one,Polynomial.map_ofNat,eval_mul,eval_add,eval_X,
      eval_one,eval_ofNat]
    decide +kernel
  have he : 2 ^ gamma quartic 2 = 16 := by rw [quartic_gamma]; decide
  have he' := congrArg (fun M => if hM : M ≠ 0 then
    let : NeZero M := ⟨hM⟩
    (rootsMod (derivative quartic) M).card else 0) he
  dsimp only at he'
  rw [dif_pos (pow_ne_zero _ Nat.prime_two.ne_zero),dif_pos (by decide : 16 ≠ 0)] at he'
  rw [j_eq quartic Nat.prime_two,he',hc]

theorem section_6_obstruction :
    ∃ (h : ℤ[X]) (hi : IsIntersective h), PositiveShape h ∧ 2 ≤ h.natDegree ∧
      let f := auxiliary hi 1
      1 < gamma f 2 ∧ 2^(gamma f 2-1) * (2-1) < j f 2 := by
  refine ⟨quartic,quartic_intersective,quartic_positive,by rw [quartic_degree]; decide,?_⟩
  simp [auxiliary_one,quartic_gamma,quartic_count]

end GroupIntersective.Extras
