import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Schur-like numbers, arXiv:2608.03661v1, equations (1) and (3).
A walk is built by one edge at a time. Only the endpoints and the two
step counts are recorded. No injectivity condition is imposed. -/
noncomputable section
open Finset
open scoped Classical
namespace SchurLike
variable {r m N : ℕ} (φ : ℕ → Fin r)

def Good (N : ℕ) (c : Fin r) (a : ℕ) : Prop := a ∈ Icc 1 N ∧ φ a = c

def Solution (N m : ℕ) : Prop :=
  ∃ (c : Fin r) (xs ys : List ℕ), xs.length = m+1 ∧ ys.length = m ∧
    (∀ a ∈ xs, Good φ N c a) ∧ (∀ a ∈ ys, Good φ N c a) ∧ xs.sum = ys.sum

theorem Solution.raise {m n N : ℕ} (h : Solution φ N m) (hm : m ≤ n) :
    Solution φ N n := by
  induction n,hm using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    obtain ⟨c,xs,ys,hx,hy,hxs,hys,he⟩ := ih
    obtain ⟨a,xs,rfl⟩ := List.exists_cons_of_ne_nil
      (show xs ≠ [] by intro he; simp [he] at hx)
    refine ⟨c,a::a::xs,a::ys,by simp [hx],by simp [hy],?_,?_,?_⟩
    · simpa using hxs
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact hxs _ List.mem_cons_self
      exact hys b hb
    · exact congrArg (a+·) he

def step (c : Fin r) (x y : ℕ) := x < y ∧ φ (y-x) = c
def edge (c : Fin r) (x y : ℕ) := step φ c x y ∨ step φ c y x

theorem edge_symm {c : Fin r} {x y : ℕ} (h : edge φ c x y) : edge φ c y x := h.symm

theorem edge_ne {c : Fin r} {x y : ℕ} (h : edge φ c x y) : x ≠ y := by
  rcases h with h|h
  · exact h.1.ne
  · exact h.1.ne'

theorem step_good {c : Fin r} {x y : ℕ} (hy : y ∈ Icc 1 (N+1)) (hx : x ∈ Icc 1 (N+1))
    (h : step φ c x y) : Good φ N c (y-x) := by
  obtain ⟨hxy,hc⟩ := h
  simp only [mem_Icc] at hx hy
  exact ⟨mem_Icc.mpr (by omega),hc⟩

def neighbors (H : Finset ℕ) (c : Fin r) (U : Finset ℕ) :=
  H.filter fun y => ∃ x ∈ U, edge φ c x y

def Independent (c : Fin r) (U : Finset ℕ) :=
  ∀ x ∈ U, ∀ y ∈ U, ¬edge φ c x y

def Z (H : Finset ℕ) (v : ℕ) (c : Fin r) : ℕ → ℕ → Finset ℕ
  | 0,j => if j = 0 then {v} else ∅
  | i+1,j => H.filter fun y =>
    (∃ x ∈ Z H v c i j, step φ c x y) ∨
    (∃ k, j = k+1 ∧ ∃ x ∈ Z H v c i k, step φ c y x)

@[simp] theorem Z_zero (H : Finset ℕ) (v : ℕ) (c : Fin r) : Z φ H v c 0 0 = {v} := rfl

variable {H : Finset ℕ} {v x i j : ℕ} {c : Fin r}

theorem Z_subset (hv : v ∈ H) (i j : ℕ) : Z φ H v c i j ⊆ H := by
  cases i with
  | zero => by_cases hj : j = 0 <;> simp [Z,hj,hv]
  | succ i => rw [Z]; exact filter_subset _ _

theorem Z_incident (hv : v ∈ H) (hi : 1 ≤ i) (hx : x ∈ Z φ H v c i j) :
    ∃ y ∈ H, edge φ c x y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [Z] at hx
  rcases (mem_filter.mp hx).2 with ⟨y,hy,he⟩|⟨k,_,y,hy,he⟩
  · exact ⟨y,Z_subset φ hv _ _ hy,Or.inr he⟩
  exact ⟨y,Z_subset φ hv _ _ hy,Or.inl he⟩

theorem equation_3 (hH : H ⊆ Icc 1 (N+1)) (hv : v ∈ H)
    (hx : x ∈ Z φ H v c i j) :
    ∃ p n : List ℕ, p.length+j = i ∧ n.length = j ∧
      (∀ a ∈ p, Good φ N c a) ∧ (∀ a ∈ n, Good φ N c a) ∧ x + n.sum = v + p.sum := by
  induction i generalizing x j with
  | zero =>
    by_cases hj : j = 0
    · subst j; simp only [Z_zero,mem_singleton] at hx
      exact ⟨[],[],by simp [hx]⟩
    · simp [Z,hj] at hx
  | succ i ih =>
    rw [Z] at hx
    obtain ⟨hxx,hstep⟩ := mem_filter.mp hx
    rcases hstep with ⟨y,hy,he⟩|⟨k,rfl,y,hy,he⟩
    · obtain ⟨p,n,hp,hn,hp',hn',ht⟩ := ih hy
      have hg := step_good φ (hH hxx) (hH (Z_subset φ hv _ _ hy)) he
      have hlt := he.1
      exact ⟨(x-y)::p,n,by simp only [List.length_cons]; omega,hn,
        by simpa using And.intro hg hp',hn',by simp only [List.sum_cons]; omega⟩
    · obtain ⟨p,n,hp,hn,hp',hn',ht⟩ := ih hy
      have hg := step_good φ (hH (Z_subset φ hv _ _ hy)) (hH hxx) he
      have hlt := he.1
      exact ⟨p,(y-x)::n,by omega,by simp [hn],hp',
        by simpa using And.intro hg hn',by simp only [List.sum_cons]; omega⟩

theorem lemma_2 (hH : H ⊆ Icc 1 (N+1)) (hv : v ∈ H)
    (hfree : ¬Solution φ N m) (hi : i ≤ m) :
    Independent φ c (Z φ H v c i j) := by
  have hne (x : ℕ) (hx : x ∈ Z φ H v c i j) (y : ℕ) (hy : y ∈ Z φ H v c i j)
      (he : step φ c x y) : False := by
    obtain ⟨p,n,hp,hn,hp',hn',ht⟩ := equation_3 φ hH hv hx
    obtain ⟨q,l,hq,hl,hq',hl',hu⟩ := equation_3 φ hH hv hy
    have hg := step_good φ (hH (Z_subset φ hv _ _ hy)) (hH (Z_subset φ hv _ _ hx)) he
    have hlt := he.1
    apply hfree
    apply Solution.raise φ _ hi
    exact ⟨c,(y-x)::(p++l),q++n,by simp only [List.length_cons,List.length_append]; omega,
      by simp only [List.length_append]; omega,by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hg
        exact (List.mem_append.mp ha).elim (hp' _) (hl' _),
      fun a ha => (List.mem_append.mp ha).elim (hq' _) (hn' _),by simp only [List.sum_cons,List.sum_append]; omega⟩
  intro x hx y hy he
  exact he.elim (hne x hx y hy) (hne y hy x hx)

theorem lemma_3 (H : Finset ℕ) (v : ℕ) (c : Fin r) (i j : ℕ) :
    neighbors φ H c (Z φ H v c i j) ⊆ Z φ H v c (i+1) j ∪ Z φ H v c (i+1) (j+1) := by
  intro y hy
  obtain ⟨hy,x,hx,he⟩ := mem_filter.mp hy
  rw [mem_union,Z,Z]
  exact he.elim (fun h => Or.inl (mem_filter.mpr ⟨hy,Or.inl ⟨x,hx,h⟩⟩))
    (fun h => Or.inr (mem_filter.mpr ⟨hy,Or.inr ⟨j,rfl,x,hx,h⟩⟩))

end SchurLike
