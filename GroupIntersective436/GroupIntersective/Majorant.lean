import GroupIntersective.MomentCost
import GroupIntersective.Projection

/-! In the induction for the level inequality, differentiating in the
coordinates S multiplies f by the centered kernel. This nonnegative
majorant records both terms (a pinned coordinate and its mean). -/
noncomputable section
open Finset Function
open scoped Classical
namespace GroupIntersective.GS

def majorant (S : Finset ℕ) (z x : Point) :=
  ∏ q ∈ S, ((if x q = z q then (q:ℝ) else 0) + 1)

variable {S Q : Finset ℕ} {z : Point} {T : ℝ}

theorem majorant_nonneg (S : Finset ℕ) (z x : Point) : 0 ≤ majorant S z x :=
  prod_nonneg fun _ _ => by split <;> positivity

theorem kernel_majorant (S : Finset ℕ) (z : Point) (n : ℤ) :
    |kernel S n z| ≤ majorant S z (residues n) := by
  rw [kernel,abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  unfold pin
  split <;> rw [abs_le] <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i]

theorem majorant_expand (S : Finset ℕ) (z : Point) (n : ℤ) :
    majorant S z (residues n) = ∑ T ∈ S.powerset, ∏ q ∈ T, pin q n z := by
  simp only [majorant,prod_add,prod_const_one,mul_one,pin]

theorem majorant_local (S : Finset ℕ) (z : Point) {x y : Point}
    (he : ∀ q ∈ S, x q = y q) : majorant S z x = majorant S z y :=
  prod_congr rfl fun i hi => by simp only [he i hi]

theorem majorant_cost (hs : S ⊆ Q) (hT : 1 ≤ T) (ht : ∀ q ∈ S, (q:ℝ) ≤ T) (z : Point) :
    Expansion Q S.card ((2*T)^S.card) (fun x => (majorant S z x:ℂ)) := by
  refine Expansion.atom hs le_rfl
    (fun x y h => congrArg Complex.ofReal (majorant_local S z h)) fun x => ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (majorant_nonneg _ _ _),←prod_const]
  refine prod_le_prod₀ (fun i hi => by split <;> positivity) fun i hi => ?_
  split <;> linarith [ht i hi]

theorem majorant_avg (hp : ∀ i ∈ S, 0 < i) (hz : ∀ i ∈ S, z i < i) :
    avg S (majorant S z) = 2^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [majorant]
  | @insert q S hq ih =>
    have h := hp _ (mem_insert_self _ _)
    have hh := hz _ (mem_insert_self _ _)
    have e (x : Point) (r : ℕ) :
        majorant (insert q S) z (update x q r) =
          ((if r = z q then (q:ℝ) else 0)+1)*majorant S z x := by
      have he : majorant S z (update x q r) = majorant S z x :=
        majorant_local S z fun i hi => update_of_ne (by rintro rfl; contradiction) _ _
      rw [majorant,prod_insert hq,update_self,←he]
      rfl
    have he (x : Point) :
        (∑ r ∈ range q, majorant (insert q S) z (update x q r)) / q =
          2*majorant S z x := by
      simp only [e,←sum_mul,sum_add_distrib,sum_ite_eq',mem_range.mpr hh,if_true,
        sum_const,card_range,nsmul_eq_mul,mul_one]
      field_simp
      ring
    rw [avg_insert hq]
    simp only [he]
    rw [avg_mul,ih (fun i hi => hp i (mem_insert_of_mem hi))
      (fun i hi => hz i (mem_insert_of_mem hi)),card_insert_of_notMem hq,pow_succ']

theorem avg_majorant_mul (hp : ∀ i ∈ S, 0 < i) (hz : ∀ i ∈ S, z i < i)
    (hd : Disjoint S Q) {g : Point → ℝ} (hg : ∀ x y : Point, (∀ i ∈ Q, x i = y i) → g x = g y) :
    avg (S ∪ Q) (fun x => majorant S z x * g x) = 2^S.card * avg Q g := by
  rw [avg_union hd,←majorant_avg hp hz]
  have he (x y : Point) : majorant S z (patch Q x y)*g (patch Q x y) =
      g y * majorant S z x := by
    rw [majorant_local S z (x := patch Q x y) (y := x)
      (fun i hi => by simp [patch,disjoint_left.mp hd hi]),
      hg (patch Q x y) y (fun i hi => by simp [patch,hi]),mul_comm]
  simp only [he,avg,←sum_mul]
  rw [←sum_div,←mul_sum]
  ring

end GroupIntersective.GS
