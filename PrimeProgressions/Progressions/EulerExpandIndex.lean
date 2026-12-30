import Progressions.SelbergExpand
import Progressions.BadPrimeLocal

/-! Index a pair of squarefree divisors at each site by a pair of sets
of sites at each prime. No multiplicities occur in this change of indices. -/
open Finset
noncomputable section
namespace Progressions.Selberg
variable {α : Type} [Fintype α] [DecidableEq α] {P : Finset ℕ}

abbrev Allocation (P : Finset ℕ) (α : Type) := ↥P → Finset α × Finset α

def selected (f : ↥P → Finset α) (i : α) :=
  (univ.filter fun p => i ∈ f p).image Subtype.val

def value (f : ↥P → Finset α) (i : α) := ∏ p ∈ selected f i, p

def divisors (f : Allocation P α) (i : α) :=
  (value (fun p => (f p).1) i,value (fun p => (f p).2) i)

def allocate (P : Finset ℕ) (D : α → ℕ × ℕ) (p : ↥P) :=
  (univ.filter (fun i => p.val ∣ (D i).1),univ.filter (fun i => p.val ∣ (D i).2))

omit [Fintype α] in
lemma selected_subset (f : ↥P → Finset α) (i : α) : selected f i ⊆ P := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  exact q.property

omit [Fintype α] in
lemma selected_mem (f : ↥P → Finset α) (i : α) (p : ↥P) :
    p.val ∈ selected f i ↔ i ∈ f p := by
  simp [selected]

variable (hp : ∀ p ∈ P, Nat.Prime p)
include hp

omit [Fintype α] in
lemma value_pos (f : ↥P → Finset α) (i : α) : 0 < value f i :=
  prod_pos (fun p h => (hp p (selected_subset f i h)).pos)

omit [Fintype α] in
lemma value_factors (f : ↥P → Finset α) (i : α) :
    (value f i).primeFactors = selected f i :=
  Nat.primeFactors_prod fun p h => hp p (selected_subset f i h)

omit [Fintype α] in
lemma value_dvd (f : ↥P → Finset α) (i : α) (p : ↥P) :
    p.val ∣ value f i ↔ i ∈ f p := by
  have he := Nat.mem_primeFactors_of_ne_zero (p:=p.val) (value_pos hp f i).ne'
  rw [value_factors hp,selected_mem,and_iff_right (hp p.val p.property)] at he
  exact he.symm

lemma allocate_divisors (f : Allocation P α) : allocate P (divisors f) = f := by
  funext p
  ext i <;> simp [allocate,divisors,value_dvd hp]

lemma divisors_injective : Function.Injective (divisors (P:=P) (α:=α)) :=
  Function.LeftInverse.injective (g:=allocate P) (allocate_divisors hp)

lemma active_divisors (f : Allocation P α) (p : ↥P) :
    active (divisors f) p.val = (f p).1 ∪ (f p).2 := by
  ext i
  simp [active,divisors,value_dvd hp]

lemma factors_subset (f : Allocation P α) : (modulus (divisors f)).primeFactors ⊆ P := by
  intro p h
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp h
  obtain ⟨i,_,hi⟩ := (hp'.prime.dvd_finsetProd_iff _).mp hd
  have hs (g : ↥P → Finset α) (hg : p ∣ value g i) : p ∈ P := by
    have hv := Nat.mem_primeFactors.mpr ⟨hp',hg,(value_pos hp g i).ne'⟩
    rw [value_factors hp] at hv
    exact selected_subset g i hv
  exact (hp'.dvd_mul.mp hi).elim (hs _) (hs _)

lemma density_divisors (W b : ℕ) (h : α → ℤ) (f : Allocation P α) :
    density W b h (divisors f) =
      ∏ p : ↥P, localDensity W b h p.val ((f p).1 ∪ (f p).2) := by
  simp_rw [← active_divisors hp f]
  rw [prod_coe_sort P (fun p => localDensity W b h p (active (divisors f) p)),density]
  refine prod_subset (factors_subset hp f) ?_
  intro p hP hn
  have he : active (divisors f) p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    apply hn
    have hpos : 0 < modulus (divisors f) := prod_pos fun i _ =>
      mul_pos (value_pos hp _ i) (value_pos hp _ i)
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp p hP,?_,hpos.ne'⟩
    have hf : p ∣ (divisors f i).1 * (divisors f i).2 :=
      (hp p hP).dvd_mul.mpr (mem_filter.mp hi).2
    exact hf.trans (dvd_prod_of_mem (fun j => (divisors f j).1 * (divisors f j).2)
      (mem_univ i))
  rw [he,density_empty (hp p hP)]

end Progressions.Selberg
