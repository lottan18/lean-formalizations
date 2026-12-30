import Progressions.BoundedMultiaffine
import Progressions.Directions

/-! Translate squarefree monomial supports from the PET induction into
successive constant and linear coefficient selections. -/

open Finset PrimeLattice.IndependentBases PrimeLattice.CoherentDensification
open PrimeLattice.BoxDuals PrimeLattice.TerminalBoxes

noncomputable section
namespace Progressions.BoundedSplit
open GCS

open PET MvPolynomial Reference
variable {G : Type} [AddCommGroup G] {m H d N s V : ℕ}

def value (x : Labels m H) (r : Mon) := ∏ j, pick (x j) ^ r j

theorem value_extend (x : Labels m H) (i : Fin H) (r : Mon) :
    value (extend x i) r = value x r * pick i ^ r m := by
  unfold value extend
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last]

def polySum (U : Finset Mon) (c : Mon → G) (x : Labels m H) : G :=
  ∑ r ∈ U, value x r • c r

def component (m k : ℕ) (c : Mon → G) (r : Mon) :=
  if r m = k then c r else 0

private theorem bit_cases {n : ℕ} (h : n ≤ 1) : n = 0 ∨ n = 1 := by omega

theorem polySum_extend (U : Finset Mon) (c : Mon → G)
    (hr : ∀ r ∈ U, r m ≤ 1) (x : Labels m H) (i : Fin H) :
    polySum U c (extend x i) =
      affine (polySum U (component m 0 c) x) (polySum U (component m 1 c) x) (pick i) := by
  unfold affine polySum
  rw [smul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro r h
  rw [value_extend]
  rcases bit_cases (hr r h) with he|he
  · simp [component,he]
  · simp [component,he,mul_smul]
    rw [smul_comm]

def coefficient (m : ℕ) (U : Finset Mon) (μ : Mon) (c : Mon → G) :=
  ∑ r ∈ U, if ∀ j : Fin m, r j = μ j then c r else 0

theorem coefficient_succ (U : Finset Mon) (μ : Mon) (c : Mon → G) :
    coefficient (m+1) U μ c = coefficient m U μ (component m (μ m) c) := by
  apply sum_congr rfl
  intro r _
  simp only [Fin.forall_fin_succ',Fin.val_castSucc,Fin.val_last,component]
  split_ifs <;> simp_all

theorem extract_sum (U : Finset Mon) (μ : Mon) (c : Mon → G)
    (hr : ∀ r ∈ U, ∀ j : Fin m, r j ≤ 1) (hμ : ∀ j : Fin m, μ j ≤ 1) :
    Extract H m (polySum U c) (coefficient m U μ c) := by
  induction m generalizing c with
  | zero =>
    rw [Extract]
    intro x
    simp [polySum,value,coefficient]
  | succ m ih =>
    rw [Extract,coefficient_succ]
    refine ⟨polySum U (component m 0 c),polySum U (component m 1 c),
      decide (μ m = 1),polySum_extend U c (fun r h => hr r h (Fin.last m)),?_⟩
    have h := ih (component m (μ m) c) (fun r h j => hr r h j.castSucc)
      (fun j => hμ j.castSucc)
    rcases bit_cases (hμ (Fin.last m)) with he|he <;>
      simp only [Fin.val_last] at he <;> simpa [he,select] using h

theorem squarefree_le {r : Mon} (hr : SquarefreeBelow m r) (j : Fin m) : r j ≤ 1 := by
  by_cases h : r j = 0
  · exact h.le.trans (by decide)
  exact (hr _ h).2.le

theorem squarefree_ext {r μ : Mon} (hr : SquarefreeBelow m r)
    (hμ : SquarefreeBelow m μ) (he : ∀ j : Fin m, r j = μ j) : r = μ := by
  ext n
  by_cases h : n < m
  · exact he ⟨n,h⟩
  have hz (t : Mon) (ht : SquarefreeBelow m t) : t n = 0 :=
    by_contra fun hn => h (ht n hn).1
  rw [hz r hr,hz μ hμ]

theorem extract_term (U : Finset Mon) (μ : Mon) (c : Mon → G)
    (hr : ∀ r ∈ U, SquarefreeBelow m r) (hμ : μ ∈ U) :
    Extract H m (polySum U c) (c μ) := by
  have he : coefficient m U μ c = c μ := by
    unfold coefficient
    rw [sum_eq_single_of_mem μ hμ]
    · simp
    · intro r hu hne
      exact if_neg (fun hh => hne (squarefree_ext (hr _ hu) (hr _ hμ) hh))
  exact he ▸ extract_sum U μ c (fun r h => squarefree_le (hr r h)) (squarefree_le (hr _ hμ))

theorem value_eq (x : Labels m H) {r : Mon} (hr : SquarefreeBelow m r) :
    value x r = ∏ i ∈ r.support, Reference.sample x i ^ r i := by
  have hsub : r.support ⊆ range m := fun i hi =>
    mem_range.mpr (hr i (Finsupp.mem_support_iff.mp hi)).1
  rw [prod_subset hsub (fun i _ hi => by
    rw [not_iff_not.mpr Finsupp.mem_support_iff] at hi
    rw [not_ne_iff.mp hi,pow_zero])]
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro j _
  simp [Reference.sample,j.isLt,pick]

variable [NeZero d]

def vector (N : ℕ) (Q : Fin d → PET.R) (r : Mon) : Box d N :=
  fun i => ((coeff r (Q i) : ℤ) : ZMod N)

theorem vector_eq {Q : Fin d → PET.R} (hQ : Good m Q) (x : Labels m H) :
    (fun i => (MvPolynomial.eval (Reference.sample x) (Q i) : ZMod N)) =
    polySum (Q 0).support (vector N Q) x := by
  funext i
  have he : (Q i).support = (Q 0).support := by
    ext r
    simp only [MvPolynomial.mem_support_iff]
    exact ⟨fun h => (hQ i r h).2 0,fun h => (hQ 0 r h).2 i⟩
  rw [MvPolynomial.eval_eq,he,Int.cast_sum,polySum,Finset.sum_apply]
  apply sum_congr rfl
  intro r hr
  rw [Pi.smul_apply,vector,zsmul_eq_mul,Int.cast_mul,mul_comm]
  rw [value_eq x (hQ 0 r (MvPolynomial.mem_support_iff.mp hr)).1]

/-- Every monomial permitted by the PET coefficient selection really
is extractable by the coordinate-by-coordinate argument. -/
theorem variable_extract {Q : Slopes s d} {μ : Fin s → Mon}
    (hQ : Eligible m V Q) (hμ : Selection Q μ) (j : Fin s) :
    Extract H m (fun x => variableBox N H m Q x j) (vector N (Q j) (μ j)) := by
  have he : (fun x => variableBox N H m Q x j) =
      (polySum ((Q j) 0).support (vector N (Q j)) : Labels m H → Box d N) :=
    funext fun x => vector_eq (hQ.good j) x
  rw [he]
  exact extract_term _ _ _ (fun r hr =>
    (hQ.good j 0 r (MvPolynomial.mem_support_iff.mp hr)).1)
    (MvPolynomial.mem_support_iff.mpr (hμ j 0))

end Progressions.BoundedSplit
