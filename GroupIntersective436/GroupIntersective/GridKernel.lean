import GroupIntersective.Tensor

/-! The mean-zero kernel on each coordinate and its reproducing identity. -/
noncomputable section
open Finset Function
open scoped Classical
namespace GroupIntersective.GS

def residues (n : ℤ) : Point := fun q => (n : ZMod q).val

def pin (q : ℕ) (n : ℤ) (x : Point) : ℝ :=
  if residues n q = x q then (q:ℝ) else 0

def kernel (S : Finset ℕ) (n : ℤ) (x : Point) : ℝ := ∏ q ∈ S, (pin q n x - 1)

variable {S T : Finset ℕ} {q : ℕ}

theorem residues_lt (n : ℤ) (hq : 0 < q) : residues n q < q := by
  let : NeZero q := ⟨hq.ne'⟩
  exact ZMod.val_lt _

theorem residues_eq (n k : ℤ) (hq : 0 < q) :
    residues n q = residues k q ↔ n ≡ k [ZMOD (q:ℤ)] := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [residues,residues,(ZMod.val_injective q).eq_iff,ZMod.intCast_eq_intCast_iff]

theorem kernel_local (S : Finset ℕ) (n : ℤ) {x y : Point} (h : ∀ i ∈ S, x i = y i) :
    kernel S n x = kernel S n y :=
  prod_congr rfl fun i hi => by simp [pin,h i hi]

theorem kernel_insert (h : q ∉ S) (n : ℤ) (x : Point) (r : ℕ) :
    kernel (insert q S) n (update x q r) =
      ((if residues n q = r then (q:ℝ) else 0)-1) * kernel S n x := by
  rw [kernel,prod_insert h]
  have he : kernel S n (update x q r) = kernel S n x :=
    kernel_local _ _ fun i hi => update_of_ne (by rintro rfl; contradiction) _ _
  simp only [kernel] at he
  rw [he]
  simp [pin,kernel]

theorem kernel_center (S : Finset ℕ) (n : ℤ) (hq : q ∈ S) (x : Point) :
    ∑ r ∈ range q, kernel S n (update x q r) = 0 := by
  conv_lhs => arg 2; ext r; rw [←insert_erase hq,kernel_insert (notMem_erase _ _)]
  rw [←sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sum_ite_eq]
  by_cases hp : q = 0
  · simp [hp]
  · simp [mem_range.mpr (residues_lt n (Nat.pos_of_ne_zero hp))]

private theorem pin_square (n k : ℤ) (hq : 0 < q) :
    (∑ r ∈ range q, ((if residues n q = r then (q:ℝ) else 0)-1) *
      ((if residues k q = r then (q:ℝ) else 0)-1)) / q =
      pin q n (residues k) - 1 := by
  have hn := mem_range.mpr (residues_lt n hq)
  have hk := mem_range.mpr (residues_lt k hq)
  simp only [sub_mul,mul_sub,one_mul,mul_one,sum_sub_distrib,ite_mul,
    zero_mul,sum_ite_eq,hn,hk,if_true,sum_const,nsmul_eq_mul,card_range,pin]
  rw [div_eq_iff (by positivity)]
  by_cases h : residues n q = residues k q
  · simp [h]; ring
  · simp [h,Ne.symm h]

theorem kernel_project (hp : ∀ q ∈ S, 0 < q) (n k : ℤ) :
    avg S (fun x => kernel S n x * kernel S k x) = kernel S n (residues k) := by
  induction S using Finset.induction_on with
  | empty => simp [kernel]
  | @insert q S hq ih =>
    have hq' := hp q (mem_insert_self _ _)
    have hu := ih (fun p h => hp p (mem_insert_of_mem h))
    rw [avg_insert hq]
    have he (x : Point) :
        (∑ r ∈ range q, kernel (insert q S) n (update x q r) *
          kernel (insert q S) k (update x q r)) / q =
          (pin q n (residues k) - 1) * (kernel S n x * kernel S k x) := by
      rw [←pin_square _ _ hq',div_mul_eq_mul_div,sum_mul]
      congr 1
      refine sum_congr rfl fun r _ => ?_
      rw [kernel_insert hq,kernel_insert hq]
      ring
    simp only [he]
    rw [avg_mul,hu,kernel,kernel,prod_insert hq]

theorem kernel_bound (hp : ∀ q ∈ S, 0 < q) (n : ℤ) (x : Point) :
    |kernel S n x| ≤ (modulus S:ℝ) := by
  rw [kernel,modulus,Finset.abs_prod,Nat.cast_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_
  have hh : (1:ℝ) ≤ i := by exact_mod_cast hp i hi
  unfold pin
  split <;> rw [abs_le] <;> constructor <;> linarith

end GroupIntersective.GS
