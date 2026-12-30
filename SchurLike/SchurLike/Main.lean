import SchurLike.Induction

/-! Hegde, Lott, Petridis and Ponagandla, arXiv:2608.03661v1, Theorem 1.
The first assertion uses their graph on N+1 vertices. The strict inequality
for the least forcing integer in (2) also needs the equality case in the
weighted induction. This is supplied by `degree_one` and `weighted_induction`.
Colorings are extended from [1,N] to ℕ. Every argument to φ in a solution
belongs to [1,N], and `theorem_1_interval` states the conclusion on [1,N]. -/
noncomputable section
open Finset
open scoped Classical
namespace SchurLike
variable {r m N : ℕ}

def Forces (m r N : ℕ) := ∀ φ : ℕ → Fin r, Solution φ N m

def S (m r : ℕ) : ℕ := sInf {N | Forces m r N}

theorem bound_eq (m r : ℕ) :
    bound m r = ∏ k ∈ Icc 1 r, (1 + 2 * (k:ℝ) ^ ((m:ℝ)⁻¹)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [bound_succ,ih,prod_Icc_succ_top (by omega)]
    rfl

theorem count (hm : 1 ≤ m) (hn : 1 ≤ N) (φ : ℕ → Fin r)
    (hfree : ¬Solution φ N m) : (N:ℝ) + 1 < bound m r := by
  let G := Icc 1 (N+1)
  have hG : G.card = N+1 := by simp [G]
  have hmass := (weighted_induction φ hm hfree G (Subset.refl _)).2 (by omega)
  have hlow : (N + 1 : ℝ) * (bound m r)⁻¹ ≤ mass φ m G G := by
    have h : (∑ _ ∈ G, weightAt m r) ≤ mass φ m G G := by
      apply sum_le_sum
      intro v _
      exact weightAt_anti m (by simpa [degree] using card_le_univ (colors φ G v))
    simpa only [sum_const,nsmul_eq_mul,hG,Nat.cast_add,Nat.cast_one,weightAt] using h
  simpa only [one_mul] using (mul_inv_lt_iff₀ (bound_pos m r)).mp (hlow.trans_lt hmass)

theorem forces_of_bound (hm : 1 ≤ m) (hn : 1 ≤ N) (h : bound m r ≤ (N:ℝ) + 1) :
    Forces m r N := by
  intro φ
  by_contra hfree
  exact (count hm hn φ hfree).not_ge h

theorem theorem_1 (hm : 1 ≤ m)
    (h : (∏ k ∈ Icc 1 r, (1 + 2 * (k:ℝ) ^ ((m:ℝ)⁻¹))) ≤ N)
    (φ : ℕ → Fin r) : Solution φ N m := by
  rw [← bound_eq] at h
  have hn := Nat.cast_pos.mp ((bound_pos _ _).trans_le h)
  exact forces_of_bound hm hn (by linarith) φ

private theorem as_tuple {l : List ℕ} {k : ℕ} (hl : l.length = k) :
    ∃ x : Fin k → ℕ, List.ofFn x = l := by
  subst k
  exact ⟨l.get,List.ofFn_get l⟩

theorem theorem_1_interval (hr : 1 ≤ r) (hm : 1 ≤ m)
    (h : (∏ k ∈ Icc 1 r, (1 + 2 * (k:ℝ) ^ ((m:ℝ)⁻¹))) ≤ N)
    (φ : ↥(Icc 1 N) → Fin r) :
    ∃ (c : Fin r) (x : Fin (m+1) → ↥(Icc 1 N)) (y : Fin m → ↥(Icc 1 N)),
      (∀ i, φ (x i) = c) ∧ (∀ j, φ (y j) = c) ∧
      (∑ i, (x i).val) = ∑ j, (y j).val := by
  let ψ (a : ℕ) := if ha : a ∈ Icc 1 N then φ ⟨a,ha⟩ else ⟨0,hr⟩
  obtain ⟨c,xs,ys,hx,hy,hxs,hys,he⟩ := theorem_1 hm h ψ
  obtain ⟨x,rfl⟩ := as_tuple hx
  obtain ⟨y,rfl⟩ := as_tuple hy
  have hx' (i) := hxs (x i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hy' (i) := hys (y i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  refine ⟨c,(fun i => ⟨x i,(hx' i).1⟩),(fun i => ⟨y i,(hy' i).1⟩),?_,?_,?_⟩
  · intro i
    simpa only [ψ,dif_pos (hx' i).1] using (hx' i).2
  · intro i
    simpa only [ψ,dif_pos (hy' i).1] using (hy' i).2
  · simpa only [List.sum_ofFn] using he

theorem S_spec (hm : 1 ≤ m) (r : ℕ) : Forces m r (S m r) :=
  Nat.sInf_mem (s:={N | Forces m r N}) ⟨⌈bound m r⌉₊,
    theorem_1 hm (by rw [← bound_eq]; exact Nat.le_ceil _)⟩

theorem S_le (h : Forces m r N) : S m r ≤ N := Nat.sInf_le (s:={n | Forces m r n}) h

theorem S_antitone (r : ℕ) {n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : S n r ≤ S m r :=
  S_le fun φ => Solution.raise φ (S_spec hm r φ) hmn

theorem S_lt_bound (hr : 1 ≤ r) (hm : 1 ≤ m) : (S m r : ℝ) < bound m r := by
  have hb := bound_mono m hr
  rw [bound_one] at hb
  by_cases hs : S m r ≤ 1
  · have hs' : (S m r : ℝ) ≤ 1 := by exact_mod_cast hs
    linarith
  by_contra! h
  have ht := forces_of_bound hm (N:=S m r - 1) (by omega) (r:=r) (by
    rw [Nat.cast_sub (by omega : 1 ≤ S m r),Nat.cast_one,sub_add_cancel]
    exact h)
  have := S_le ht
  omega

theorem bound_le_factorial (m r : ℕ) :
    bound m r ≤ 3^r * (r.factorial:ℝ)^((m:ℝ)⁻¹) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [bound_succ,pow_succ,Nat.factorial_succ,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
    have hi : factor m (r+1) ≤ 3*radical m (r+1) := by
      unfold factor
      linarith [radical_ge_one m (Nat.succ_pos r)]
    refine (mul_le_mul ih hi (factor_pos _ _).le (by positivity)).trans_eq ?_
    unfold radical
    ring

theorem equation_2 (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (S m r : ℝ) < (∏ k ∈ Icc 1 r, (1 + 2 * (k:ℝ) ^ ((m:ℝ)⁻¹))) ∧
    (∏ k ∈ Icc 1 r, (1 + 2 * (k:ℝ) ^ ((m:ℝ)⁻¹))) ≤ 3^r * (r.factorial:ℝ)^((m:ℝ)⁻¹) := by
  rw [← bound_eq]
  exact ⟨S_lt_bound hr hm,bound_le_factorial _ _⟩

end SchurLike
