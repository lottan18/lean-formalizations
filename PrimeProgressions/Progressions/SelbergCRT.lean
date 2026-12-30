import Progressions.SelbergDensity
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Simultaneous congruences in the scalar correlation (2.6)

The period is the product of the distinct primes in the congruences.
A complete period has precisely the product density by the Chinese
remainder theorem. The incomplete period costs at most its length.
-/

open Finset PrimeLattice.IndependentBases PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes
noncomputable section
namespace Progressions.Selberg

variable {P : Finset ℕ} {q N : ℕ}

def period (P : Finset ℕ) := ∏ p ∈ P, p

theorem period_pos (hp : ∀ p ∈ P, Nat.Prime p) : 0 < period P :=
  prod_pos fun p h => (hp p h).pos

def residues (hp : ∀ p ∈ P, Nat.Prime p) (x : Fin (period P)) (p : P) : Fin p.val :=
  ⟨x.val % p.val, Nat.mod_lt _ (hp _ p.property).pos⟩

theorem crt (hp : ∀ p ∈ P, Nat.Prime p) : Function.Bijective (residues hp) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_, ?_⟩
  · intro y
    let a (p : ℕ) := if h : p ∈ P then (y ⟨p,h⟩).val else 0
    have hn : ∀ p ∈ P, id p ≠ 0 := fun p h => (hp p h).ne_zero
    have hc : (P : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
      fun p h q h' hne => (Nat.coprime_primes (hp p h) (hp q h')).mpr hne
    let z := Nat.chineseRemainderOfFinset a id P hn hc
    refine ⟨⟨z.val,Nat.chineseRemainderOfFinset_lt_prod a id hn hc⟩,?_⟩
    funext p
    apply Fin.ext
    change z.val % p.val = (y p).val
    have he : z.val % p.val = a p.val % p.val := z.property _ p.property
    rw [he,show a p.val = (y p).val by simp [a,p.property], Nat.mod_eq_of_lt (y p).isLt]
  · rw [Fintype.card_pi,Fintype.card_fin]
    simp only [Fintype.card_fin]
    exact (prod_coe_sort P id).symm

def periodicProduct (P : Finset ℕ) (f : ℕ → ℕ → ℝ) (x : ℕ) : ℝ :=
  ∏ p ∈ P, f p (x % p)

def mean (p : ℕ) (f : ℕ → ℝ) := average (fun x : Fin p => f x.val)

theorem period_mean (hp : ∀ p ∈ P, Nat.Prime p) (f : ℕ → ℕ → ℝ) :
    mean (period P) (periodicProduct P f) = ∏ p ∈ P, mean p (f p) := by
  let g (p : P) (x : Fin p.val) := f p x.val
  have hf : (∏ p : P, average (g p)) =
      average (fun x : ∀ p : P, Fin p.val => ∏ p, g p (x p)) := by
    simp only [average,prod_div_distrib,Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod]
  rw [← prod_coe_sort]
  change _ = ∏ p : P, average (g p)
  rw [hf,← average_equiv (Equiv.ofBijective _ (crt hp))]
  apply congrArg average
  funext x
  exact (prod_coe_sort P (fun p => f p (x.val % p))).symm

theorem mean_eq (q : ℕ) (f : ℕ → ℝ) : mean q f = (∑ x ∈ range q, f x)/q := by
  rw [mean,average,Fintype.card_fin,Fin.sum_univ_eq_sum_range]

theorem mean_zmod [NeZero N] (f : ℕ → ℝ) :
    average (fun x : ZMod N => f x.val) = mean N f := by
  rw [← average_equiv (ZMod.finEquiv N).toEquiv]
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem centered_block (hq : 0 < q) (f : ℕ → ℝ) (hf : ∀ i, f (i%q) = f i) (k : ℕ) :
    ∑ x ∈ range (q*k), (f x - mean q f) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih,zero_add,sum_sub_distrib,sum_const,card_range,
      nsmul_eq_mul,mean_eq,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
    apply sub_eq_zero.mpr
    apply sum_congr rfl
    intro i hi
    calc
      _ = f ((q*k+i)%q) := (hf _).symm
      _ = f i := by rw [add_comm, Nat.add_mul_mod_self_left,hf]

theorem short_period (hq : 0 < q) (hN : 0 < N) (f : ℕ → ℝ)
    (hf : ∀ i, f (i%q) = f i) (hu : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    |mean N f - mean q f| ≤ q/(N:ℝ) := by
  have : NeZero q := ⟨hq.ne'⟩
  have h₀ : 0 ≤ mean q f := average_nonneg _ fun i => (hu _).1
  have h₁ : mean q f ≤ 1 := (average_mono (g := fun _ => 1)
    (fun i : Fin q => (hu i.val).2)).trans_eq (average_const 1)
  have he : mean N f - mean q f =
      (∑ x ∈ range N, (f x - mean q f))/N := by
    rw [mean_eq N,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ (by positivity : (N:ℝ) ≠ 0)]
  rw [he, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  conv => lhs; arg 1; arg 1; arg 1; rw [← Nat.div_add_mod N q]
  rw [sum_range_add,centered_block hq f hf,zero_add]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 1) ?_).trans ?_)
  · intro i _
    obtain ⟨ha,hb⟩ := hu (q * (N/q) + i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simpa using (Nat.mod_lt N hq).le

theorem mean_error [NeZero N] (hp : ∀ p ∈ P, Nat.Prime p) (f : ℕ → ℕ → ℝ)
    (hu : ∀ p ∈ P, ∀ i, f p i ∈ Set.Icc (0:ℝ) 1) :
    |average (fun x : ZMod N => periodicProduct P f x.val) -
        ∏ p ∈ P, mean p (f p)| ≤ period P / (N:ℝ) := by
  rw [mean_zmod, ← period_mean hp]
  apply short_period (period_pos hp) (NeZero.pos N)
  · intro i
    exact prod_congr rfl fun p h =>
      congrArg (f p) (Nat.mod_mod_of_dvd _ (dvd_prod_of_mem id h))
  · intro i
    exact ⟨prod_nonneg fun p h => (hu p h _).1,
      prod_le_one (fun p h => (hu p h _).1) fun p h => (hu p h _).2⟩

end Progressions.Selberg
