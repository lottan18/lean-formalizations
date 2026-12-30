import OddPowers.Main

/-! # Theorem 1.2 of arXiv:2609.16595v1

The bases are replaced by the positive powers aⱼ^(K/kⱼ)
as in the paragraph immediately preceding the theorem. -/
noncomputable section
open Finset
namespace OddPowers

variable {s : ℕ} {k : Fin s → ℕ} {σ : ℝ}

def common (k : Fin s → ℕ) := univ.lcm k

def AvoidsMixed (k : Fin s → ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ a : Fin s → ℕ, (∀ j, 0 < a j) → x ≠ y + ∑ j, a j^(k j)

def UpperMixed (k : Fin s → ℕ) (σ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    ∀ A ⊆ Icc 1 N, AvoidsMixed k A →
      (A.card:ℝ) ≤ C * (N:ℝ)^(1-save (common k) (s*σ)+ε)

lemma common_odd (ho : ∀ i, Odd (k i)) : Odd (common k) := by
  have hp (S : Finset (Fin s)) : Odd (∏ i ∈ S, k i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi]
      exact (ho i).mul ih
  exact (hp univ).of_dvd_nat (lcm_dvd fun i hi => dvd_prod_of_mem _ hi)

lemma common_gt_one (ho : ∀ i, Odd (k i)) (hk : ∃ i, k i ≠ 1) : 1 < common k := by
  obtain ⟨i,hi⟩ := hk
  have h1 := Nat.odd_iff.mp (ho i)
  have h2 := Nat.odd_iff.mp (common_odd ho)
  exact lt_of_lt_of_le (by omega : 1 < k i)
    (Nat.le_of_dvd (show 0 < common k by omega) (dvd_lcm (mem_univ i)))

lemma AvoidsMixed.common_power {A : Finset ℕ} (ha : AvoidsMixed k A) :
    Avoids (common k) s A := by
  intro x hx y hy a hpos
  have h := ha x hx y hy (fun i => a i^(common k/k i)) (fun i => pow_pos (hpos i) _)
  have he (i : Fin s) : (a i^(common k/k i))^(k i) = a i^common k := by
    rw [← pow_mul,Nat.div_mul_cancel (show k i ∣ common k from dvd_lcm (mem_univ i))]
  simpa only [he] using h

theorem theorem_1_2 (ho : ∀ i, Odd (k i)) (hk : ∃ i, k i ≠ 1)
    (hs : 0 < s) (he : Even s) (hsk : s ≤ common k) (hσ : Admissible (common k) σ) :
    UpperMixed k σ := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := theorem_1_1 (common_gt_one ho hk) (common_odd ho) hs he hsk hσ ε hε
  exact ⟨C,hC,fun N hN A hA ha => h N hN A hA ha.common_power⟩

/-- Unconditional classical Weyl specialization of Theorem 1.2. -/
theorem theorem_1_2_classical (ho : ∀ i, Odd (k i)) (hk : ∃ i, k i ≠ 1)
    (hs : 0 < s) (he : Even s) (hsk : s ≤ common k) :
    UpperMixed k ((2:ℝ)^(1-(common k:ℝ))) :=
  theorem_1_2 ho hk hs he hsk
    (classical_admissible (odd_degree (common_gt_one ho hk) (common_odd ho)))

end OddPowers
