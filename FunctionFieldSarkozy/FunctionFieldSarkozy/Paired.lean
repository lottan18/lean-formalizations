import FunctionFieldSarkozy.Cutoff

/-!
# Corrected §10, Case 2

Use the cutoff from Case 1 and impose the zero congruences on all *later*
primes, also in the first row. The least-degree requirement is unchanged.
This makes the largest differing index control both degree and divisibility.
The two signed residues and number of binary choices are as in Case 2.
-/
namespace FunctionFieldSarkozy.Correction
open FunctionFieldSarkozy.Paper Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n m : ℕ}

def leftIndex (i : Fin (m/2)) : Fin m := ⟨2*i,by omega⟩
def rightIndex (i : Fin (m/2)) : Fin m := ⟨2*i+1,by omega⟩

theorem indices (i : Fin (m/2)) : leftIndex i < rightIndex i := Nat.lt_succ_self _

theorem indices_lt {i j : Fin (m/2)} (h : i < j) : rightIndex i < leftIndex j := by
  change 2*i.val+1 < 2*j.val
  omega

def PairedSuffix (P : Fin m → K[X]) (i : Fin (m/2)) (f : K[X]) : Prop :=
  f.Monic ∧ P (leftIndex i) ∣ f + 1 ∧ P (rightIndex i) ∣ f - 1 ∧
    ∀ j, rightIndex i < j → P j ∣ f

theorem paired_sequence [Fintype K] (D : OrderedPrimes (K:=K) n) (hs : 0 < degreeMass K n) :
    ∃ F, ∀ i, Record (PairedSuffix D.P) (degreeMass K n) F i := by
  apply least_sequence
  intro i t ht
  have h (j) := (mem_primes.mp (D.valid j)).2
  rw [← D.total] at hs ht
  obtain ⟨f,hm,hf,hd⟩ := monic_representative D.P (fun j => (h j).1) (fun j => (h j).2)
    D.coprime (fun j => if leftIndex i = j then -1 else if rightIndex i = j then 1 else 0) hs ht
  refine ⟨f,⟨hm,by simpa using hf (leftIndex i),
    by simpa [(indices i).ne] using hf (rightIndex i),?_⟩,hd⟩
  intro j hj
  simpa [hj.ne,((indices i).trans hj).ne] using hf j

theorem paired_large [Fintype K] (D : OrderedPrimes (K:=K) n)
    (hs : 3*n < degreeMass K n) {F : Fin (J K n / 2) → K[X]}
    (hF : ∀ i, Record (PairedSuffix D.P) (degreeMass K n) F i) (i) :
    n < (F i).natDegree := by
  let z : Fin (J K n / 2) := ⟨0,by have := i.isLt; omega⟩
  have hz : n < (F z).natDegree := by
    let S := univ.erase (leftIndex z)
    have hp : ∏ j ∈ S.erase (rightIndex z), D.P j ∣ F z := by
      refine prod_dvd_of_coprime (D.coprime.set_pairwise _) ?_
      intro j hj
      have h1 := (mem_erase.mp hj).1
      have h2 := (mem_erase.mp (mem_erase.mp hj).2).1
      refine (hF z).1.2.2.2 j ?_
      have e1 : j.val ≠ 1 := fun he => h1 (Fin.ext he)
      have e2 : j.val ≠ 0 := fun he => h2 (Fin.ext he)
      change 1 < j.val
      omega
    have hdeg := natDegree_le_of_dvd hp (hF z).1.1.ne_zero
    rw [natDegree_prod _ _ (fun j _ => (mem_primes.mp (D.valid j)).2.1.ne_zero)] at hdeg
    have hsum : ∑ j ∈ S, (D.P j).natDegree + (D.P (leftIndex z)).natDegree = degreeMass K n :=
      (sum_erase_add univ (fun j => (D.P j).natDegree) (mem_univ (leftIndex z))).trans D.total
    have he : rightIndex z ∈ S := mem_erase.mpr ⟨(indices z).ne',mem_univ _⟩
    have hsum' := sum_erase_add S (fun j => (D.P j).natDegree) he
    have hpz := (mem_primes.mp (D.valid (leftIndex z))).1
    have hpz' := (mem_primes.mp (D.valid (rightIndex z))).1
    omega
  rcases (show z ≤ i from Nat.zero_le _).eq_or_lt with h | h
  · exact h ▸ hz
  · exact hz.trans ((hF i).2.1 z h)

/-- Isolate the largest differing digit, retaining its sign. -/
theorem leading_signed {F : Fin m → K[X]}
    (hF : StrictMono fun i => (F i).natDegree)
    (hl : ∀ i, 0 < (F i).natDegree) {S T : Finset (Fin m)} (hne : S ≠ T) :
    ∃ i U, (∀ j ∈ U, j < i) ∧ binarySum F S - binarySum F T = (if i ∈ S then F i else -F i) +
        (∑ j ∈ U, if j ∈ S then F j else -F j) ∧
      (binarySum F S - binarySum F T).natDegree = (F i).natDegree := by
  let V := univ.filter fun i => ¬(i ∈ S ↔ i ∈ T)
  let f := fun i => if i ∈ S then F i else -F i
  have hdeg (i) : (f i).natDegree = (F i).natDegree := by unfold f; split <;> simp
  have hv : V.Nonempty := by
    by_contra h
    apply hne
    ext i
    by_contra h'
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
  have he : binarySum F S - binarySum F T = ∑ j ∈ V, f j := by
    unfold binarySum V
    have e (A : Finset (Fin m)) : ∑ j ∈ A, F j = ∑ j, if j ∈ A then F j else 0 := by
      rw [← sum_filter]
      simp
    rw [e S,e T,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro j _
    by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [f,hs,ht]
  let i := V.max' hv
  have hu (j) (hj : j ∈ V.erase i) : j < i :=
    lt_of_le_of_ne (le_max' V j (mem_erase.mp hj).2) (mem_erase.mp hj).1
  have hd : (∑ j ∈ V.erase i, f j).natDegree ≤ (F i).natDegree - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun j hj => by rw [hdeg]; exact Nat.le_sub_one_of_lt (hF (hu j hj))
  rw [← add_sum_erase V f (max'_mem _ hv)] at he
  refine ⟨i,V.erase i,hu,he,?_⟩
  rw [he,natDegree_add_eq_left_of_natDegree_lt, hdeg]
  rw [hdeg]
  exact hd.trans_lt (Nat.sub_lt (hl i) one_pos)

theorem paired_set [Fintype K] (D : OrderedPrimes (K:=K) n)
    (hs : 3*n < degreeMass K n) {N : ℕ} (hN : degreeMass K n + J K n ≤ N) :
    ∃ A : Finset K[X], Bounded N A ∧ Avoids A ∧ A.card = 2^(J K n/2) := by
  obtain ⟨F,hF⟩ := paired_sequence D (by omega)
  have hf : StrictMono fun i => (F i).natDegree := fun i j h => (hF j).2.1 i h
  have hl := paired_large D hs hF
  have h₀ (i) : 0 < (F i).natDegree := (Nat.zero_le n).trans_lt (hl i)
  have hinj : Function.Injective (binarySum F) := by
    intro S T h
    by_contra hne
    obtain ⟨i,_,_,_,hd⟩ := leading_signed hf h₀ hne
    rw [h, sub_self,natDegree_zero] at hd
    exact (h₀ i).ne hd
  refine ⟨univ.image (binarySum F),?_,?_,by simp [card_image_of_injective _ hinj]⟩
  · intro g hg
    obtain ⟨S,_,rfl⟩ := mem_image.mp hg
    exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (hF j).2.2.1.trans ((Nat.add_le_add_left (by omega) _).trans hN)
  · intro g hg f hf'
    obtain ⟨S,_,rfl⟩ := mem_image.mp hg
    obtain ⟨T,_,rfl⟩ := mem_image.mp hf'
    by_cases he : S = T
    · simp [he]
    obtain ⟨i,U,hu,hd,hd'⟩ := leading_signed hf h₀ he
    have hdiv : ∃ j, D.P j ∣ binarySum F S - binarySum F T + 1 := by
      rw [hd,add_right_comm]
      have htail (k) (hk : leftIndex i ≤ k) :
          D.P k ∣ ∑ j ∈ U, if j ∈ S then F j else -F j := by
        apply dvd_sum
        intro j hj
        have h := (hF j).1.2.2.2 k ((indices_lt (hu j hj)).trans_le hk)
        split
        · exact h
        · exact dvd_neg.mpr h
      split
      · exact ⟨_,dvd_add (hF i).1.2.1 (htail _ le_rfl)⟩
      · rw [show -F i + 1 = -(F i - 1) by ring]
        exact ⟨_,dvd_add (dvd_neg.mpr (hF i).1.2.2.1) (htail _ (indices i).le)⟩
    obtain ⟨j,hj⟩ := hdiv
    have hq := mem_primes.mp (D.valid j)
    intro hirr
    have hle := natDegree_le_of_dvd (hq.2.1.associated_of_dvd hirr hj).dvd' hq.2.1.ne_zero
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one,hd']; exact h₀ i),hd'] at hle
    exact (hl i).not_ge (hle.trans hq.1)

end
end FunctionFieldSarkozy.Correction
