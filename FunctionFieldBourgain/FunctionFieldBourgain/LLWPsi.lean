import FunctionFieldBourgain.LLWSystem

/-! # Estimating Ψ in Lê–Liu–Wooley (3.7) -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset
open scoped Classical
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ}
  [Fact p.Prime] [CharP F p] {r : ι → ℕ} {i : ι} {s t : ℕ}

def shiftedSum (p : ℕ) (r : ι → ℕ) (t : ℕ) (γ : ↥(shadow p r) → Torus F) (l : F[X]) :=
  ∑ w ∈ ball F t, character (shadowMap p r) γ (l*w)

def otherValue (p : ℕ) (r : ι → ℕ) (i : ι) (j : ↥(shadow p r))
    (h : ↥(rest p r i) → F[X]) : F[X] :=
  if hj : strip p j ∈ rest p r i then h ⟨_,hj⟩ ^ (p^j.val.factorization p) else 0

def otherPhase (hr : ∀ j, 0 < r j) (γ : ↥(shadow p r) → Torus F) (i : ι)
    (l : F[X]) (h : ↥(rest p r i) → F[X]) : ℂ :=
  traceCharacter F (∑ j ∈ univ.erase (liftIndex p hr i),
    γ j (l^j.val * otherValue p r i j h))

private theorem trace_sum {T : Type*} (u : Finset T) (f : T → F) :
    traceCharacter F (∑ j ∈ u, f j) = ∏ j ∈ u, traceCharacter F (f j) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih => rw [sum_insert ha,prod_insert ha,AddChar.map_add_eq_mul,ih]

theorem tuple_character (hr : ∀ j, 0 < r j) (hi : StarMax p r i)
    (γ : ↥(shadow p r) → Torus F) (l : F[X]) (w : Fin s → F[X]) :
    (∏ j, character (shadowMap p r) γ (l*w j)) =
      otherPhase hr γ i l (others p r i w) * traceCharacter F
        (multiplyFreq (γ (liftIndex p hr i)) (l^(r i)) (powerSum (r i) w)) := by
  simp only [character,phase,dotResidue,momentCurve,shadowMap,mul_pow]
  rw [← trace_sum,sum_comm,otherPhase,← AddChar.map_add_eq_mul,
    ← sum_erase_add _ _ (mem_univ (liftIndex p hr i))]
  congr 1
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro j hj
    have hne : j.val ≠ r i := fun h => (mem_erase.mp hj).1 (Subtype.ext h)
    rw [otherValue,dif_pos (other_mem hi j.2 hne)]
    change _ = γ j (l^j.val * powerSum (strip p j.val) w ^ p^j.val.factorization p)
    rw [← powerSum_strip,powerSum,mul_sum,map_sum]
  · simp only [multiplyFreq_apply,powerSum,map_sum,liftIndex]

theorem shiftedSum_pow (hr : ∀ j, 0 < r j) (hi : StarMax p r i)
    (γ : ↥(shadow p r) → Torus F) (l : F[X]) (s : ℕ) :
    shiftedSum p r t γ l ^ s =
      ∑ w ∈ tuples F s t, otherPhase hr γ i l (others p r i w) * traceCharacter F
        (multiplyFreq (γ (liftIndex p hr i)) (l^(r i)) (powerSum (r i) w)) := by
  have h := prod_univ_sum (fun _ : Fin s => ball F t)
    (fun _ w => character (shadowMap p r) γ (l*w))
  simp only [prod_const,card_univ,Fintype.card_fin] at h
  exact h.trans (sum_congr rfl fun w _ => tuple_character hr hi γ l w)

theorem rectangle_mk {κ : Type*} [Fintype κ] {f : κ → F[X]} {L : κ → ℕ}
    (h : ∀ j, f j ∈ ball F (L j)) : f ∈ rectangle F L := Fintype.mem_piFinset.mpr h

/-- The separated large sieve followed by the solution count, (3.8)–(3.9). -/
theorem psi_le (hr : ∀ j, 0 < r j) (hi : StarMax p r i)
    (γ : ↥(shadow p r) → Torus F) (S : Finset F[X])
    (hs : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬Close (r i*t)
      (multiplyFreq (γ (liftIndex p hr i)) (u^(r i)) -
       multiplyFreq (γ (liftIndex p hr i)) (v^(r i)))) (s : ℕ) :
    (∑ l ∈ S, ‖shiftedSum p r t γ l‖^(2*s)) ≤
      (Fintype.card F:ℝ)^(weight p r*t) * J F p r s t := by
  let H := rectangle F (fun j : ↥(rest p r i) => j.val*t)
  have hf (w) (hw : w ∈ tuples F s t) : others p r i w ∈ H :=
    rectangle_mk fun j =>
      powerSum_mem hw (independent_pos (mem_erase.mp j.2).2)
  have hc : (H.card:ℝ) * (Fintype.card F:ℝ)^(r i*t) =
      (Fintype.card F:ℝ)^(weight p r*t) := by exact_mod_cast card_rest F hr hi t
  have hm := moment_sieve (tuples F s t) H (others p r i) (powerSum (r i)) hf
    (fun _ hw => powerSum_mem hw (hr i)) S (fun l =>
      multiplyFreq (γ (liftIndex p hr i)) (l^(r i))) hs
    (otherPhase hr γ i) (fun _ _ => AddChar.norm_apply _ _)
  rw [hc] at hm
  have hJ := J_bound (F:=F) (s:=s) (t:=t) hi
  apply le_trans _ (hm.trans (mul_le_mul_of_nonneg_left hJ (by positivity)))
  exact sum_le_sum fun l _ => by
    rw [Nat.mul_comm 2 s,pow_mul,← norm_pow,shiftedSum_pow hr hi]

end FunctionFieldBourgain.LLWProof
