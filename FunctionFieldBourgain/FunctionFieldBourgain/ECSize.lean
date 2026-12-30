import FunctionFieldBourgain.KLZSmall

/-! # Weighted monomials for the nonsingular solution bound
A dimension inequality for each total degree gives the exact product
of the degrees, using only polynomial growth of the number of monomials. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Finset Filter
open scoped Classical
variable {I : Type*} [Fintype I] {d : I → ℕ} {n : ℕ}

def powers (I : Type*) [Fintype I] (n : ℕ) :=
  (Fintype.piFinset (fun _ : I => range (n+1))).filter fun m => (∑ i, m i) ≤ n

def weighted (d : I → ℕ) (n : ℕ) :=
  (powers I n).filter fun m => (∑ i, d i * m i) ≤ n

theorem mem_powers {m : I → ℕ} : m ∈ powers I n ↔ (∑ i, m i) ≤ n := by
  rw [powers,mem_filter]
  refine and_iff_right_of_imp (fun h => Fintype.mem_piFinset.mpr (fun i => ?_))
  exact mem_range.mpr (Nat.lt_succ_of_le
    ((single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h))

theorem powers_size (I : Type*) [Fintype I] (n : ℕ) :
    (powers I n).card ≤ (n+1)^Fintype.card I := by
  rw [powers]
  apply (card_filter_le _ _).trans_eq
  simp [Fintype.card_piFinset]

theorem powers_nonempty (I : Type*) [Fintype I] (n : ℕ) :
    0 < (powers I n).card := card_pos.mpr ⟨fun _ => 0,mem_powers.mpr (by simp)⟩

theorem powers_to_weighted (hd : ∀ i, 0 < d i) (n : ℕ) :
    (powers I n).card ≤ (weighted d n).card * ∏ i, d i := by
  let T := Fintype.piFinset (fun i => range (d i))
  have hT : T.card = ∏ i, d i := by simp [T,Fintype.card_piFinset]
  rw [← hT,← card_product]
  apply card_le_card_of_injOn (fun m => ((fun i => m i / d i),fun i => m i % d i))
  · intro m hm
    have hs := mem_powers.mp hm
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powers.mpr
      ((sum_le_sum (fun i _ => Nat.div_le_self (m i) (d i))).trans hs),
      (sum_le_sum (fun i _ => Nat.mul_div_le (m i) (d i))).trans hs⟩,
      Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.mod_lt _ (hd i))⟩
  · intro a _ b _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    funext i
    exact (Nat.div_add_mod (a i) (d i)).symm.trans
      ((congrArg₂ (fun q r => d i*q+r) (congrFun h₁ i) (congrFun h₂ i)).trans
      (Nat.div_add_mod (b i) (d i)))

theorem degree_product_bound (hd : ∀ i, 0 < d i) (C S : ℕ)
    (hstep : ∀ n : ℕ, S*(weighted d n).card ≤ (powers I (n+C)).card) :
    S ≤ ∏ i, d i := by
  let D := ∏ i, d i
  have hD : 0 < D := prod_pos fun i _ => hd i
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  by_contra! h
  let R := S / (D:ℝ)
  have hR : 1 < R := (one_lt_div hD').mpr (Nat.cast_lt.mpr h)
  have hR' := zero_lt_one.trans hR
  have hg (n : ℕ) : R^n ≤ ((powers I (n*C)).card:ℝ) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact_mod_cast (show 1 ≤ (powers I (0*C)).card from powers_nonempty I _)
    | succ n ih =>
      rw [pow_succ,Nat.succ_mul]
      refine (mul_le_mul_of_nonneg_right ih hR'.le).trans ?_
      dsimp only [R]
      rw [← mul_div_assoc,div_le_iff₀ hD']
      have hb : (powers I (n*C)).card * S ≤ (powers I (n*C+C)).card * D := by
        refine (Nat.mul_le_mul_right S (powers_to_weighted hd (n*C))).trans ?_
        rw [mul_comm _ S,← mul_assoc]
        exact Nat.mul_le_mul_right _ (hstep _)
      exact_mod_cast hb
  let r := Fintype.card I
  have ht := tendsto_pow_const_div_const_pow_of_one_lt r hR
  obtain ⟨n,hn,hn'⟩ := ((ht.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < 1/(C+1:ℝ)^r))).and (eventually_ge_atTop 1)).exists
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow] at hn
  have hc := (powers_size I (n*C)).trans
    (Nat.pow_le_pow_left (show n*C+1 ≤ n*(C+1) by rw [Nat.mul_add]; omega) r)
  have hu : ((powers I (n*C)).card:ℝ) ≤ (n*(C+1:ℝ))^r := by exact_mod_cast hc
  exact hn.not_ge ((hg n).trans hu)

end FunctionFieldBourgain.EC
