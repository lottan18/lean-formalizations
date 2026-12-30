import SchurLike.Rotation

/-! Weights for the remark following Theorem 1. Use the triangle bounds
2 and 5 at degrees one and two, then multiply by 1 + 2(d/2)^(1/m). -/
noncomputable section
open Finset
open scoped Classical
namespace SchurLike.Refined

def root (m d : ℕ) := ((d:ℝ)/2) ^ (m:ℝ)⁻¹
def cost (m d : ℕ) : ℝ := if d ≤ 1 then 2 else if d = 2 then 5/2 else 1 + 2*root m d
def product (m d : ℕ) := ∏ i ∈ range d, cost m (i+1)
def w (m d : ℕ) := (product m d)⁻¹

variable {d m k : ℕ}

theorem root_ge_one (m : ℕ) (hd : 2 ≤ d) : 1 ≤ root m d :=
  Real.one_le_rpow (by have : (2:ℝ) ≤ d := by exact_mod_cast hd
                       linarith) (by positivity)

theorem root_pow (hm : 1 ≤ m) (d : ℕ) : root m d ^ m = (d:ℝ)/2 :=
  Real.rpow_inv_natCast_pow (by positivity) (by omega)

theorem cost_eq (m : ℕ) (hd : 3 ≤ d) : cost m d = 1+2*root m d := by
  simp [cost,show ¬d ≤ 1 by omega,show d ≠ 2 by omega]

theorem cost_mono (m : ℕ) : Monotone (cost m) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n ≤ 2
  · interval_cases n
    · norm_num [cost]
    · norm_num [cost]
    · have h := root_ge_one m (by decide : 2 ≤ 2+1)
      rw [cost_eq m (by decide : 3 ≤ 2+1)]
      norm_num [cost] at *
      linarith
  rw [cost_eq m (by omega : 3 ≤ n),cost_eq m (by omega : 3 ≤ n+1)]
  have h : root m n ≤ root m (n+1) :=
    Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by positivity)
  linarith

theorem cost_pos (m d : ℕ) : 0 < cost m d :=
  lt_of_lt_of_le (by norm_num [cost]) (cost_mono m (Nat.zero_le d))

theorem product_pos (m d : ℕ) : 0 < product m d :=
  prod_pos fun _ _ => cost_pos _ _

theorem w_pos (m d : ℕ) : 0 < w m d := inv_pos.mpr (product_pos _ _)

theorem product_succ (m d : ℕ) : product m (d+1) = product m d * cost m (d+1) :=
  prod_range_succ _ _

@[simp] theorem product_zero (m : ℕ) : product m 0 = 1 := by simp [product]
@[simp] theorem product_one (m : ℕ) : product m 1 = 2 := by norm_num [product,cost]
@[simp] theorem product_two (m : ℕ) : product m 2 = 5 := by
  rw [show 2 = 1+1 by rfl,product_succ,product_one]
  norm_num [cost]

theorem product_mono (m : ℕ) : Monotone (product m) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [product_succ]
  exact le_mul_of_one_le_right (product_pos _ _).le
    (le_trans (by norm_num [cost]) (cost_mono m (Nat.zero_le _)))

theorem w_anti (m : ℕ) : Antitone (w m) :=
  fun _ _ h => inv_anti₀ (product_pos _ _) (product_mono m h)

theorem w_gain {e : ℕ} (m : ℕ) (he : e < k) (hd : d ≤ k) :
    cost m d * w m k ≤ w m e := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  apply le_trans _ (w_anti m (show e ≤ a by omega))
  apply (mul_le_mul_of_nonneg_right (cost_mono m hd) (w_pos _ _).le).trans_eq
  rw [w,product_succ,w]
  have := cost_pos m (a+1)
  field_simp

theorem cost_bound (m : ℕ) (hd : 1 ≤ d) : cost m d * w m d ≤ 1 := by
  simpa only [w,product_zero,inv_one] using w_gain m (show 0 < d from hd) le_rfl

variable {r : ℕ} (φ : ℕ → Fin r) {H U V : Finset ℕ}

def total (m : ℕ) (H U : Finset ℕ) := ∑ x ∈ U, w m (degree φ H x)

theorem total_nonneg (m : ℕ) (H U : Finset ℕ) : 0 ≤ total φ m H U :=
  sum_nonneg fun _ _ => (w_pos _ _).le

theorem total_mono (m : ℕ) (H : Finset ℕ) (h : U ⊆ V) :
    total φ m H U ≤ total φ m H V :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (w_pos _ _).le)

theorem total_union (m : ℕ) (H U V : Finset ℕ) :
    total φ m H (U ∪ V) ≤ total φ m H U + total φ m H V :=
  (le_add_of_nonneg_right (total_nonneg φ m H (U ∩ V))).trans_eq sum_union_inter

/-- The initial pigeonhole step, summed over all colors incident to v. -/
theorem first_sum (m : ℕ) {v : ℕ} (hv : v ∈ H) :
    total φ m H H - w m (degree φ H v) ≤
      ∑ c ∈ colors φ H v, total φ m H (neighbors φ H c {v}) := by
  let W := fun x => w m (degree φ H x)
  let C := colors φ H v
  have he (c : Fin r) : total φ m H (neighbors φ H c {v}) =
      ∑ y ∈ H, if edge φ c v y then W y else 0 := by
    simp [total,neighbors,W,sum_filter]
  simp_rw [he]
  rw [sum_comm]
  change (∑ y ∈ H, W y) - W v ≤ _
  rw [← add_sum_erase H W hv,add_sub_cancel_left]
  have hp (c : Fin r) (y : ℕ) : 0 ≤ if edge φ c v y then W y else 0 := by
    split
    · exact (w_pos _ _).le
    · exact le_rfl
  apply le_trans (b:=∑ y ∈ H.erase v, ∑ c ∈ C, if edge φ c v y then W y else 0)
  · apply sum_le_sum
    intro y hy
    obtain ⟨hneq,hy⟩ := mem_erase.mp hy
    obtain ⟨c,hc⟩ := edge_exists φ hneq.symm
    have hm : c ∈ C := (mem_colors φ).mpr ⟨y,hy,hc⟩
    apply le_trans _ (single_le_sum (f:=fun i => if edge φ i v y then W y else 0)
      (fun i _ => hp i y) hm)
    rw [if_pos hc]
  · exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      fun y _ _ => sum_nonneg fun c _ => hp c y

end SchurLike.Refined
