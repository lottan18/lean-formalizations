import FunctionFieldBourgain.LLWShift

/-! # Lê–Liu–Wooley (3.6) through (3.9)
Combine the partition into (k,g)-sets, the separation lemma and the
mean value estimate. All powers of the field size remain explicit. -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset Filter
open scoped Classical
variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] {p : ℕ}
  [Fact p.Prime] [CharP F p] {r : ι → ℕ} {i : ι} {s t n M k : ℕ}

def primePool (M : ℕ) (g : F[X]) :=
  (ball F (M+1)).filter fun l =>
    l.Monic ∧ l.natDegree = M ∧ Irreducible l ∧ IsCoprime l g

/-- The prime polynomial theorem in the range needed in (3.5). -/
def PrimeCount (F : Type*) [Field F] [Fintype F] : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ M : ℕ in atTop, ∀ g : F[X], Monic g → g.natDegree ≤ k*M →
    (Fintype.card F:ℝ)^M / (2*M) ≤ (primePool M g).card

/-- Lemma 2.4. The labels are the indices within congruence classes of kth powers. -/
def KGPartition (F : Type*) [Field F] [Fintype F] (p : ℕ) : Prop :=
  ∀ k : ℕ, ¬p ∣ k → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ g : F[X], Monic g → ∀ A : Finset F[X], (∀ l ∈ A, IsCoprime l g) →
      ∃ (m : ℕ) (c : F[X] → ℕ), (m:ℝ) ≤ C * (Fintype.card F:ℝ)^(δ*g.natDegree) ∧
        (∀ l ∈ A, c l ∈ range m) ∧ (∀ a ∈ range m, KG k g (A.filter (fun l => c l = a)))

theorem J_nonneg (F : Type*) [Field F] [Fintype F] (p : ℕ) (r : ι → ℕ) (s t : ℕ) :
    0 ≤ J F p r s t := by
  unfold J
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem norm_ge {α : ι → Torus F} {η : ℝ} (hh : threshold F η ≤ ‖weyl r n α‖ₑ) :
    (Fintype.card F:ℝ)^(-η) ≤ ‖weyl r n α‖ := by
  rw [← ofReal_norm] at hh
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rwa [threshold,← ENNReal.toReal_rpow,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (norm_nonneg _)] at he

/-- Inequality just before (3.10), prior to cancelling the common
q^(2s(N−M)) and absorbing factors into the epsilon losses. -/
theorem moment_bounds (hr' : Function.Injective r) (hr : ∀ j, 0 < r j)
    (hi : StarMax p r i) {α : ι → Torus F} {η : ℝ}
    (hh : threshold F η ≤ ‖weyl r n α‖ₑ) {g : F[X]}
    (hg : Reduced g (roundFrac (α i) g))
    (hd : g.natDegree ≤ r i*M) (ha : Close (r i*M) (multiplyFreq (α i) g))
    (hbad : ¬(g.natDegree ≤ M ∧ Close (r i*n-M) (multiplyFreq (α i) g)))
    (hM : 0 < M) (hn : 2*M ≤ n)
    (hc : (Fintype.card F:ℝ)^M / (2*M) ≤ (primePool M g).card)
    {m : ℕ} {c : F[X] → ℕ} (hcol : ∀ l ∈ primePool M g, c l ∈ range m)
    (hkg : ∀ a ∈ range m, KG (r i) g ((primePool M g).filter (fun l => c l = a))) (s : ℕ) :
    (Fintype.card F:ℝ)^M / (2*M) *
      ((Fintype.card F:ℝ)^(n-M) * (Fintype.card F:ℝ)^(-η))^(2*s) ≤
    m * ((Fintype.card F:ℝ)^(weight p r * (n-M)) * J F p r s (n-M)) := by
  have hp : 0 < ((primePool M g).card:ℝ) := lt_of_lt_of_le (by positivity) hc
  have hS := card_pos.mp (Nat.cast_pos.mp hp)
  have hl : ∀ l ∈ primePool M g, Monic l ∧ l.natDegree = M :=
    fun _ h => ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
  obtain ⟨γ,hγ,hshift⟩ := shift_holder hr' hr hi α (by omega : M ≤ n) hl hS s
  refine le_trans (mul_le_mul hc (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (norm_ge hh) (by positivity)) _) (by positivity) hp.le)
    (hshift.trans ?_)
  rw [← sum_fiberwise_of_maps_to hcol]
  have he := hd.trans (Nat.mul_le_mul_left (r i) (show M ≤ n-M by omega))
  refine (sum_le_sum (s:=range m)
    (g:=fun _ => (Fintype.card F:ℝ)^(weight p r * (n-M)) * J F p r s (n-M))
    (fun a h => psi_le hr hi γ _ ?_ s)).trans_eq ?_
  · rw [hγ]
    exact spacing hi.1 hg ha he (fun _ hu => hl _ (mem_filter.mp hu).1) (hkg a h) hbad
  · rw [sum_const,card_range,nsmul_eq_mul]

end FunctionFieldBourgain.LLWProof
