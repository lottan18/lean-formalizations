import Early.SumProductBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalized logarithms

The logarithm of the least element becomes zero. On the subgroup of
logarithms of positive rationals we use the rational exponential to
transport progressions back to the original set. -/

noncomputable section
open Finset
open scoped Pointwise
namespace Early.SumProduct
namespace Projection
variable {A : Finset ℕ} {m a : ℕ} {x y d : ℝ}

def ratLogs : AddSubgroup ℝ where
  carrier := {u | ∃ q : ℚ, (q:ℝ) = Real.exp u}
  zero_mem' := ⟨1,by simp⟩
  add_mem' := by
    rintro u v ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p*q,by rw [Rat.cast_mul,hp,hq,Real.exp_add]⟩
  neg_mem' := by
    rintro u ⟨p,hp⟩
    exact ⟨p⁻¹,by rw [Rat.cast_inv,hp,Real.exp_neg]⟩

def expQ (x : ℝ) : ℚ := Function.invFun (fun q : ℚ => (q:ℝ)) (Real.exp x)

theorem cast_expQ (hx : x ∈ ratLogs) : (expQ x : ℝ) = Real.exp x := by
  obtain ⟨q,hq⟩ := hx
  rw [expQ,← hq,Function.leftInverse_invFun Rat.cast_injective q]

theorem expQ_pos (hx : x ∈ ratLogs) : 0 < expQ x := by
  have h : 0 < (expQ x : ℝ) := by rw [cast_expQ hx]; exact Real.exp_pos _
  exact_mod_cast h

theorem expQ_gt_one (hd : d ∈ ratLogs) (hp : 0 < d) : 1 < expQ d := by
  have h : 1 < (expQ d : ℝ) := by rw [cast_expQ hd]; exact Real.one_lt_exp_iff.mpr hp
  exact_mod_cast h

theorem expQ_add (hx : x ∈ ratLogs) (hy : y ∈ ratLogs) :
    expQ (x+y) = expQ x * expQ y := by
  apply Rat.cast_injective (α:=ℝ)
  rw [Rat.cast_mul,cast_expQ hx,cast_expQ hy,cast_expQ (ratLogs.add_mem hx hy),Real.exp_add]

def logAt (m a : ℕ) := Real.log ((a:ℝ) / m)
def unlog (m : ℕ) (x : ℝ) : ℚ := m * expQ x

theorem logAt_self (hm : 0 < m) : logAt m m = 0 := by
  rw [logAt,div_self (by positivity),Real.log_one]

theorem logAt_nonneg (hm : 0 < m) (ha : m ≤ a) : 0 ≤ logAt m a :=
  Real.log_nonneg ((one_le_div (by positivity : 0 < (m:ℝ))).mpr (by exact_mod_cast ha))

theorem logAt_mem (hm : 0 < m) (ha : 0 < a) : logAt m a ∈ ratLogs := by
  refine ⟨(a:ℚ) / m,?_⟩
  rw [logAt,Real.exp_log (by positivity)]
  push_cast
  rfl

theorem expQ_logAt (hm : 0 < m) (ha : 0 < a) : expQ (logAt m a) = (a:ℚ) / m := by
  apply Rat.cast_injective (α:=ℝ)
  rw [cast_expQ (logAt_mem hm ha),logAt,Real.exp_log (by positivity)]
  push_cast
  rfl

theorem unlog_logAt (hm : 0 < m) (ha : 0 < a) : unlog m (logAt m a) = a := by
  rw [unlog,expQ_logAt hm ha,mul_div_cancel₀ _ (by positivity)]

theorem unlog_inj (hm : 0 < m) (hx : x ∈ ratLogs) (hy : y ∈ ratLogs)
    (h : unlog m x = unlog m y) : x = y := by
  have he : expQ x = expQ y := mul_left_cancel₀ (by positivity : (m:ℚ) ≠ 0) h
  apply Real.exp_injective
  rw [← cast_expQ hx,← cast_expQ hy,he]

def logs (m : ℕ) (A : Finset ℕ) := A.image (logAt m)

theorem logs_mem (hm : 0 < m) (hp : ∀ a ∈ A, 0 < a) (hx : x ∈ logs m A) : x ∈ ratLogs := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact logAt_mem hm (hp a ha)

theorem logs_card (hm : 0 < m) (hp : ∀ a ∈ A, 0 < a) : (logs m A).card = A.card := by
  refine card_image_iff.mpr ?_
  intro a ha b hb he
  have ht := congrArg (unlog m) he
  rw [unlog_logAt hm (hp a ha),unlog_logAt hm (hp b hb)] at ht
  exact_mod_cast ht

theorem unlog_image (hm : 0 < m) (hp : ∀ a ∈ A, 0 < a) :
    (logs m A).image (unlog m) = castA A := by
  rw [logs,image_image]
  exact image_congr fun a ha => unlog_logAt hm (hp a ha)

theorem logAt_mul (hm : 0 < m) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    logAt m a + logAt m b = logAt (m*m) (a*b) := by
  unfold logAt
  rw [← Real.log_mul (by positivity) (by positivity),Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

theorem logs_add_card (hm : 0 < m) (hp : ∀ a ∈ A, 0 < a) :
    (logs m A + logs m A).card = (A*A).card := by
  have he : logs m A + logs m A = logs (m*m) (A*A) := by
    ext u
    constructor
    · intro hu
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hu
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨a*b,mem_mul.mpr ⟨a,ha,b,hb,rfl⟩,(logAt_mul hm (hp a ha) (hp b hb)).symm⟩
    · intro hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp ht
      exact mem_add.mpr ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,logAt_mul hm (hp a ha) (hp b hb)⟩
  rw [he]
  apply logs_card (by positivity)
  intro t ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp ht
  exact Nat.mul_pos (hp a ha) (hp b hb)

end Projection
end Early.SumProduct
