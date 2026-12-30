import FunctionFieldSarkozy.Rows

/-! §10, Case 1. The exact suffix congruences, binary sums and leading index argument. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n m : ℕ}

def Suffix (P : Fin m → K[X]) (i : Fin m) (f : K[X]) : Prop :=
  f.Monic ∧ P i ∣ f + 1 ∧ ∀ j, i < j → P j ∣ f

/-- The successive minimal choices, as in the paper. -/
theorem suffix_sequence [Fintype K] (D : OrderedPrimes (K:=K) n) (hs : 0 < degreeMass K n) :
    ∃ F, ∀ i, Record (Suffix D.P) (degreeMass K n) F i := by
  apply least_sequence
  intro i t ht
  have h (j) := (mem_primes.mp (D.valid j)).2
  rw [← D.total] at hs ht
  obtain ⟨f,hm,hf,hd⟩ := monic_representative D.P (fun j => (h j).1) (fun j => (h j).2)
    D.coprime (fun j => if i = j then -1 else 0) hs ht
  refine ⟨f,⟨hm,by simpa using hf i,?_⟩,hd⟩
  intro j hj
  simpa [hj.ne] using hf j

theorem suffix_large [Fintype K] (D : OrderedPrimes (K:=K) n)
    (hs : 2*n < degreeMass K n) {F : Fin (J K n) → K[X]}
    (hF : ∀ i, Record (Suffix D.P) (degreeMass K n) F i) (i) :
    n < (F i).natDegree := by
  let z : Fin (J K n) := ⟨0,by have := i.isLt; omega⟩
  have hz : n < (F z).natDegree := by
    have hp : ∏ j ∈ univ.erase z, D.P j ∣ F z := by
      refine prod_dvd_of_coprime (D.coprime.set_pairwise _) ?_
      intro j hj
      exact (hF z).1.2.2 j (lt_of_le_of_ne (by exact Nat.zero_le _) (mem_erase.mp hj).1.symm)
    have hdeg := natDegree_le_of_dvd hp (hF z).1.1.ne_zero
    rw [natDegree_prod _ _ (fun j _ => (mem_primes.mp (D.valid j)).2.1.ne_zero)] at hdeg
    have hsum := sum_erase_add univ (fun j => (D.P j).natDegree) (mem_univ z)
    rw [D.total] at hsum
    have hpz := (mem_primes.mp (D.valid z)).1
    omega
  rcases (show z ≤ i from Nat.zero_le _).eq_or_lt with h | h
  · exact h ▸ hz
  · exact hz.trans ((hF i).2.1 z h)

/-- The binary choices are subsets of indices. -/
def binarySum (F : Fin m → K[X]) (S : Finset (Fin m)) := ∑ i ∈ S, F i

theorem leading_index [CharP K 2] {F : Fin m → K[X]}
    (hF : StrictMono fun i => (F i).natDegree)
    (hl : ∀ i, 0 < (F i).natDegree) {S T : Finset (Fin m)} (hne : S ≠ T) :
    ∃ i U, (∀ j ∈ U, j < i) ∧ binarySum F S - binarySum F T = F i + ∑ j ∈ U, F j ∧
      (binarySum F S - binarySum F T).natDegree = (F i).natDegree := by
  let V := univ.filter fun i => ¬(i ∈ S ↔ i ∈ T)
  have hv : V.Nonempty := by
    by_contra h
    apply hne
    ext i
    by_contra h'
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
  have he : binarySum F S - binarySum F T = ∑ j ∈ V, F j := by
    unfold binarySum V
    have e (A : Finset (Fin m)) : ∑ j ∈ A, F j = ∑ j, if j ∈ A then F j else 0 := by
      rw [← sum_filter]
      simp
    rw [e S,e T,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro j _
    by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [hs,ht,CharTwo.neg_eq]
  let i := V.max' hv
  have hu (j) (hj : j ∈ V.erase i) : j < i :=
    lt_of_le_of_ne (le_max' V j (mem_erase.mp hj).2) (mem_erase.mp hj).1
  have hd : (∑ j ∈ V.erase i, F j).natDegree ≤ (F i).natDegree - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun j hj => Nat.le_sub_one_of_lt (hF (hu j hj))
  rw [← add_sum_erase V F (max'_mem _ hv)] at he
  refine ⟨i,V.erase i,hu,he,?_⟩
  rw [he]
  exact natDegree_add_eq_left_of_natDegree_lt (hd.trans_lt (Nat.sub_lt (hl i) one_pos))

theorem binary_set [Fintype K] [CharP K 2] (D : OrderedPrimes (K:=K) n)
    (hs : 2*n < degreeMass K n) {N : ℕ} (hN : degreeMass K n + J K n ≤ N) :
    ∃ A : Finset K[X], Bounded N A ∧ Avoids A ∧ A.card = 2^(J K n) := by
  obtain ⟨F,hF⟩ := suffix_sequence D (by omega)
  have hf : StrictMono fun i => (F i).natDegree := fun i j h => (hF j).2.1 i h
  have hl := suffix_large D hs hF
  have h₀ (i) : 0 < (F i).natDegree := (Nat.zero_le n).trans_lt (hl i)
  have hinj : Function.Injective (binarySum F) := by
    intro S T h
    by_contra hne
    obtain ⟨i,_,_,_,hd⟩ := leading_index hf h₀ hne
    rw [h, sub_self,natDegree_zero] at hd
    exact (h₀ i).ne hd
  refine ⟨univ.image (binarySum F),?_,?_,by simp [card_image_of_injective _ hinj]⟩
  · intro g hg
    obtain ⟨S,_,rfl⟩ := mem_image.mp hg
    exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (hF j).2.2.1.trans ((Nat.add_le_add_left j.isLt.le _).trans hN)
  · intro g hg f hf'
    obtain ⟨S,_,rfl⟩ := mem_image.mp hg
    obtain ⟨T,_,rfl⟩ := mem_image.mp hf'
    by_cases he : S = T
    · simp [he]
    obtain ⟨i,U,hu,hd,hd'⟩ := leading_index hf h₀ he
    have hdiv : D.P i ∣ binarySum F S - binarySum F T + 1 := by
      rw [hd,add_right_comm]
      exact dvd_add (hF i).1.2.1 (dvd_sum fun j hj => (hF j).1.2.2 i (hu j hj))
    have hq := mem_primes.mp (D.valid i)
    intro hirr
    have hle := natDegree_le_of_dvd (hq.2.1.associated_of_dvd hirr hdiv).dvd' hq.2.1.ne_zero
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one,hd']; exact h₀ i),hd'] at hle
    exact (hl i).not_ge (hle.trans hq.1)

end
end FunctionFieldSarkozy.Paper
