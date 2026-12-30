import Progressions.Sieve
import Mathlib.Data.Fintype.BigOperators

/-! Removing one prime from the transformed Maynard coefficients.
We first expand each divisor sum in the normalized Ramanujan basis.
Only the factor at the removed prime changes on a given residue class. -/
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical
noncomputable section
namespace Progressions.Twins.Slice

variable {k n p r : ℕ}

def mob (d : ℕ) : ℝ := (μ d : ℝ) * d
def partialSum (r n : ℕ) := ∑ d ∈ n.divisors with d ∣ r, mob d
def kernel (r n : ℕ) : ℝ := partialSum r n / r.totient

lemma insert_prime (hp : p.Prime) (hc : ¬ p ∣ r) :
    partialSum (p*r) n = (if p ∣ n then 1-(p:ℝ) else 1) * partialSum r n := by
  let s := n.divisors.filter fun d => d ∣ p*r
  let u := n.divisors.filter fun d => d ∣ r
  have hs : s.filter (fun d => ¬ p ∣ d) = u := by
    ext d
    simp only [s,u,mem_filter]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      exact ⟨h₁,(hp.coprime_iff_not_dvd.mpr h₃).symm.dvd_of_dvd_mul_left h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨h₁,dvd_mul_of_dvd_right h₂ _⟩,fun hd => hc (hd.trans h₂)⟩
  change ∑ d ∈ s, mob d = _ * ∑ d ∈ u, mob d
  rw [← sum_filter_add_sum_filter_not s (fun d => p ∣ d),hs]
  by_cases hn : p ∣ n
  · have h : ∑ d ∈ s with p ∣ d, mob d = (-(p:ℝ)) * ∑ d ∈ u, mob d := by
      rw [mul_sum]
      symm
      apply sum_bij (fun d _ => p*d)
      · intro d hd
        obtain ⟨hd,hr⟩ := mem_filter.mp hd
        have hcop := hp.coprime_iff_not_dvd.mpr (fun h => hc (h.trans hr))
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨hcop.mul_dvd_of_dvd_of_dvd hn (Nat.mem_divisors.mp hd).1,
            (Nat.mem_divisors.mp hd).2⟩,mul_dvd_mul_left _ hr⟩,dvd_mul_right _ _⟩
      · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
      · intro a ha
        obtain ⟨ha,d,rfl⟩ := mem_filter.mp ha
        obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
        obtain ⟨h₃,h₄⟩ := Nat.mem_divisors.mp h₁
        exact ⟨d,mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨(dvd_mul_left _ _).trans h₃,h₄⟩,Nat.dvd_of_mul_dvd_mul_left hp.pos h₂⟩,rfl⟩
      · intro d hd
        have hcop := hp.coprime_iff_not_dvd.mpr (fun h => hc (h.trans (mem_filter.mp hd).2))
        unfold mob
        rw [isMultiplicative_moebius.map_mul_of_coprime hcop,moebius_apply_prime hp]
        push_cast
        ring
    rw [if_pos hn,h]
    ring
  · rw [if_neg hn,sum_eq_zero,zero_add,one_mul]
    intro d hd
    exact (hn ((mem_filter.mp hd).2.trans (Nat.mem_divisors.mp
      (mem_filter.mp (mem_filter.mp hd).1).1).1)).elim

lemma kernel_mul_prime (hp : p.Prime) (hc : ¬ p ∣ r) :
    kernel (p*r) n = (if p ∣ n then -1 else 1/((p:ℝ)-1)) * kernel r n := by
  unfold kernel
  rw [insert_prime hp hc,Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hc),
    Nat.totient_prime hp,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one]
  have he : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [mul_div_mul_comm]
  congr 1
  split
  · exact (div_eq_iff (sub_ne_zero.mpr he.ne')).mpr (by ring)
  · rfl

def raise (p : ℕ) (j : Fin k) (r : Fin k → ℕ) :=
  fun i => (if j = i then p else 1) * r i

lemma raise_prod (j : Fin k) (r : Fin k → ℕ) :
    ∏ i, raise p j r i = p * ∏ i, r i := by
  simp only [raise,prod_mul_distrib,prod_ite_eq,mem_univ,if_true]

def ψ (h r : Fin k → ℕ) (n : ℕ) := ∏ i, kernel (r i) (n+h i)

lemma raise_eval {r : Fin k → ℕ} (hp : p.Prime) (hc : ¬ p ∣ ∏ i, r i)
    (j : Fin k) (h : Fin k → ℕ) (n : ℕ) :
    ψ h (raise p j r) n = (if p ∣ n+h j then -1 else 1/((p:ℝ)-1)) * ψ h r n := by
  have he (i : Fin k) : kernel (raise p j r i) (n+h i) =
      (if j = i then (if p ∣ n+h i then -1 else (1:ℝ)/(p-1)) else 1) *
        kernel (r i) (n+h i) := by
    by_cases hij : j = i
    · simp only [raise,if_pos hij]
      exact kernel_mul_prime hp (fun hd => hc (hd.trans (dvd_prod_of_mem r (mem_univ i))))
    · simp [raise,hij]
  unfold ψ
  simp only [he,prod_mul_distrib,prod_ite_eq,mem_univ,if_true]


variable {E : Finset (Fin k → ℕ)}

def away (E : Finset (Fin k → ℕ)) (p : ℕ) :=
  E.filter fun r => ¬ p ∣ ∏ i, r i

lemma decompose (hp : p.Prime)
    (hs : ∀ r ∈ E, Squarefree (∏ i, r i))
    (hd : ∀ r ∈ E, ∀ d : Fin k → ℕ, (∀ i, d i ∣ r i) → d ∈ E)
    (F : (Fin k → ℕ) → ℝ) (hF : ∀ r ∉ E, F r = 0) :
    ∑ r ∈ E, F r = ∑ r ∈ away E p, (F r + ∑ j, F (raise p j r)) := by
  rw [sum_add_distrib,← sum_filter_add_sum_filter_not E (fun r => p ∣ ∏ i, r i),add_comm]
  apply congrArg (fun z => (∑ r ∈ away E p, F r) + z)
  rw [← sum_product']
  let f (x : (Fin k → ℕ) × Fin k) := raise p x.2 x.1
  let T := away E p ×ˢ (univ : Finset (Fin k))
  have he : ∑ x ∈ T, F (f x) = ∑ x ∈ T with f x ∈ E, F (f x) := by
    symm
    exact sum_subset (filter_subset _ _) fun x hx hn =>
      hF (f x) (fun h => hn (mem_filter.mpr ⟨hx,h⟩))
  change _ = ∑ x ∈ T, F (f x)
  rw [he]
  symm
  apply sum_bij (fun x _ => f x)
  · rintro ⟨r,j⟩ hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by
      change p ∣ ∏ i, raise p j r i
      rw [raise_prod]
      exact dvd_mul_right _ _⟩
  · rintro ⟨r,j⟩ hr ⟨s,l⟩ hs' hf
    have hps : ¬ p ∣ ∏ i, s i :=
      (mem_filter.mp (mem_product.mp (mem_filter.mp hs').1).1).2
    change raise p j r = raise p l s at hf
    have hj : j = l := by
      by_contra h
      have h' := congrFun hf j
      simp [raise,Ne.symm h] at h'
      exact hps ((show p ∣ s j by rw [← h']; exact dvd_mul_right _ _).trans
        (dvd_prod_of_mem s (mem_univ j)))
    subst l
    have : r = s := by
      funext i
      exact Nat.eq_of_mul_eq_mul_left (by split <;> have := hp.pos <;> omega :
        0 < if j = i then p else 1) (congrFun hf i)
    rw [this]
  · intro r hr
    obtain ⟨hr,hrp⟩ := mem_filter.mp hr
    obtain ⟨j,_,u,hu⟩ := (hp.prime.dvd_finsetProd_iff r).mp hrp
    let s := Function.update r j u
    have hjs : raise p j s = r := by
      funext i
      by_cases hj : j = i
      · subst i; simp [raise,s,hu]
      · simp [raise,s,hj,Ne.symm hj]
    have hse : s ∈ E := hd r hr s fun i => by
      conv_rhs => rw [← hjs]
      exact dvd_mul_left _ _
    have hsp : ¬ p ∣ ∏ i, s i := by
      intro h
      have he := (Nat.squarefree_iff_prime_squarefree.mp (hs r hr)) p hp
      apply he
      rw [← hjs,raise_prod]
      exact mul_dvd_mul_left _ h
    refine ⟨(s,j),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hse,hsp⟩,mem_univ _⟩,?_⟩,hjs⟩
    change raise p j s ∈ E
    rw [hjs]; exact hr
  · intros; rfl


def slice (p : ℕ) (i : Fin k) (y : (Fin k → ℕ) → ℝ) (r : Fin k → ℕ) : ℝ :=
  y r - y (raise p i r) +
    ∑ j ∈ univ.erase i, y (raise p j r) * (1 / ((p:ℝ)-1))

theorem slice_identity (hp : p.Prime)
    (hs : ∀ r ∈ E, Squarefree (∏ i, r i))
    (hd : ∀ r ∈ E, ∀ d : Fin k → ℕ, (∀ i, d i ∣ r i) → d ∈ E)
    (y : (Fin k → ℕ) → ℝ) (hy : ∀ r ∉ E, y r = 0)
    (h : Fin k → ℕ) (i : Fin k)
    (hn : ∀ j, p ∣ n+h j ↔ j = i) :
    ∑ r ∈ E, y r * ψ h r n =
      ∑ r ∈ away E p, slice p i y r * ψ h r n := by
  rw [decompose hp hs hd _ (fun r hr => by rw [hy r hr,zero_mul])]
  refine sum_congr rfl fun r hr => ?_
  have hc := (mem_filter.mp hr).2
  rw [← add_sum_erase _ _ (mem_univ i),raise_eval hp hc,if_pos ((hn i).mpr rfl)]
  unfold slice
  rw [add_mul,sum_mul]
  have he (j : Fin k) (hj : j ∈ univ.erase i) :
      y (raise p j r) * ψ h (raise p j r) n =
      y (raise p j r) * (1 / ((p:ℝ)-1)) * ψ h r n := by
    rw [raise_eval hp hc,if_neg (mt (hn j).mp (mem_erase.mp hj).1),mul_assoc]
  rw [sum_congr rfl he]
  ring

theorem slice_bound {i : Fin k} {y : (Fin k → ℕ) → ℝ}
    {r : Fin k → ℕ} (hp : p.Prime) {B L : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j, |y (raise p j r)| ≤ B)
    (hd : |y r - y (raise p i r)| ≤ L) :
    |slice p i y r| ≤ L + (k:ℝ)*B*2/p := by
  apply (abs_add_le _ _).trans
  apply add_le_add hd
  apply (abs_sum_le_sum_abs _ _).trans
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < (p:ℝ)-1 := by linarith
  apply (sum_le_sum (g := fun _ => B * (2/(p:ℝ))) ?_).trans
  · rw [sum_const,nsmul_eq_mul]
    have hk : ((univ.erase i).card:ℝ) ≤ k := by
      exact_mod_cast (card_erase_le (a:=i) (s:=univ)).trans_eq (card_univ.trans (Fintype.card_fin _))
    exact (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ B * (2/(p:ℝ)))).trans_eq
      (by ring)
  · intro j _
    rw [abs_mul,abs_of_pos (by positivity : 0 < 1/((p:ℝ)-1))]
    exact mul_le_mul (hb j) ((div_le_div_iff₀ h1 (by positivity)).mpr (by linarith))
      (by positivity) hB

end Progressions.Twins.Slice
