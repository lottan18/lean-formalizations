import GroupIntersective.Tensor

/-! Each coefficient on d coordinates occurs in the total derivative
energy exactly 2^d times. -/
noncomputable section
open Finset
open scoped Classical
namespace GroupIntersective.GS

variable {Q S : Finset ℕ} {F : Family} {d m : ℕ}

theorem mass_nonneg (F : Family) (Q : Finset ℕ) : 0 ≤ mass F Q :=
  sum_nonneg fun _ _ => avg_nonneg fun _ _ => sq_nonneg _

theorem deriv_nonneg (F : Family) (Q S : Finset ℕ) (x : Point) : 0 ≤ deriv F Q S x :=
  sum_nonneg fun _ _ => avg_nonneg fun _ _ => sq_nonneg _

theorem deriv_zero (hd : Homogeneous F d) (hs : d < S.card) (x : Point) :
    deriv F Q S x = 0 := by
  unfold deriv
  refine sum_eq_zero fun T _ => ?_
  have h := hs.trans_le (card_le_card (subset_union_left (s₂ := T)))
  simp [avg,hd _ h.ne']

theorem avg_deriv (F : Family) (hs : S ⊆ Q) :
    avg S (deriv F Q S) =
      ∑ U ∈ Q.powerset, if S ⊆ U then avg U (fun x => ‖F U x‖^2) else 0 := by
  unfold deriv
  rw [avg_sum,←sum_filter]
  refine sum_bij' (fun T _ => S ∪ T) (fun U _ => U \ S) ?_ ?_ ?_ ?_ ?_
  · intro T ht
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hs
      (Subset.trans (mem_powerset.mp ht) sdiff_subset)), subset_union_left⟩
  · intro U hu
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hu).1) (Subset.refl _))
  · intro T ht
    have h : Disjoint S T := disjoint_sdiff.mono_right (mem_powerset.mp ht)
    ext i
    by_cases hi : i ∈ S
    · simp [hi,disjoint_left.mp h hi]
    · simp [hi]
  · exact fun U hu => union_sdiff_of_subset (mem_filter.mp hu).2
  · intro T ht
    have h : Disjoint S T := disjoint_sdiff.mono_right (mem_powerset.mp ht)
    exact (avg_union h (fun x => ‖F (S ∪ T) x‖^2)).symm

theorem sum_deriv (hd : Homogeneous F d) (Q : Finset ℕ) :
    ∑ S ∈ Q.powerset, avg S (deriv F Q S) = 2^d * mass F Q := by
  refine (sum_congr rfl (fun S hs => avg_deriv F (mem_powerset.mp hs))).trans ?_
  rw [sum_comm,mass,mul_sum]
  refine sum_congr rfl fun U hu => ?_
  have he : Q.powerset.filter (· ⊆ U) = U.powerset := by
    ext S
    simp only [mem_filter,mem_powerset]
    exact and_iff_right_of_imp fun h => h.trans (mem_powerset.mp hu)
  rw [←sum_filter,he,sum_const,nsmul_eq_mul,card_powerset]
  by_cases h : U.card = d
  · simp [h]
  · simp [hd _ h,avg]

private theorem geometric {m : ℕ} (hm : 8 ≤ m) :
    (16*(m:ℝ))^m * (1/(64*(m:ℝ)))^(m-1) ≤ 1 := by
  have h : 16*(m:ℝ) ≤ 4^(m-1) := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [show n+1-1 = n-1+1 by omega,pow_succ]
      push_cast
      have h : (8:ℝ) ≤ n := by exact_mod_cast hn
      linarith
  have hp : 0 < m := by omega
  rw [←pow_sub_one_mul (show m ≠ 0 by omega) (16*(m:ℝ)), mul_right_comm,←mul_pow,
    show 16*(m:ℝ)*(1/(64*(m:ℝ)))=1/4 by field_simp; norm_num, one_div,inv_pow,inv_mul_eq_div]
  exact (div_le_iff₀ (by positivity)).mpr (by simpa using h)


private theorem coefficient {a b D N : ℝ} {k : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD : 0 ≤ D) (hN : 0 ≤ N) (hm : 1 ≤ m) (hk : k ≤ d)
    (h : D ≤ b^k * N) (hg : a^m * b^(m-1) ≤ 1) :
    (a^(2*m))^k * (a^(d-k)*D)^m ≤ ((a^m)^d * N^(m-1)) * D := by
  have hd : D^m ≤ (b^k*N)^(m-1) * D := by
    rw [←pow_sub_one_mul (by omega : m ≠ 0) D]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD h _) hD
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity))
    (by positivity)).trans ?_
  calc
    _ = (a^m*b^(m-1))^k * (((a^m)^d * N^(m-1)) * D) := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
      have h1 : 2*m*k+(d-k)*m=m*k+m*d := by
        calc
          _ = m*k+m*((d-k)+k) := by ring
          _ = _ := by rw [Nat.sub_add_cancel hk]
      rw [←mul_assoc,←pow_add,h1,pow_add,Nat.mul_comm k]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hg)

theorem hypercontractive (hc : Centered F) (hd : Homogeneous F d)
    (hm : 8 ≤ m) (hp : ∀ q ∈ Q, 0 < q)
    (hg : ∀ S ⊆ Q, ∀ x ∈ grid S, deriv F Q S x ≤
      (1/(64*(m:ℝ)))^S.card * mass F Q) :
    avg Q (fun x => ‖block F Q ∅ x‖^(2*m)) ≤
      2^d * ((16*(m:ℝ))^m)^d * (mass F Q)^m := by
  have hm' : 1 ≤ m := by omega
  let c := ((16*(m:ℝ))^m)^d * (mass F Q)^(m-1)
  refine (tensor_bound hc hd hm' hp).trans ?_
  calc
    _ ≤ ∑ S ∈ Q.powerset, c * avg S (deriv F Q S) := by
      refine sum_le_sum fun S hs => ?_
      rw [←avg_mul,←avg_mul]
      refine avg_mono fun x hx => ?_
      rcases le_or_gt S.card d with h|h
      · exact coefficient (by positivity) (by positivity) (deriv_nonneg _ _ _ _)
          (mass_nonneg _ _) hm' h (hg S (mem_powerset.mp hs) x hx) (geometric hm)
      · simp [deriv_zero hd h,show m ≠ 0 by omega]
    _ = _ := by
      rw [←mul_sum,sum_deriv hd Q]
      unfold c
      rw [←pow_sub_one_mul (by omega : m ≠ 0) (mass F Q)]
      ring

end GroupIntersective.GS
