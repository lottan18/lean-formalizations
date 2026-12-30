import Early.CoverBasic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

/-! Proposition 2.3 by double counting incidences over one period.
We keep integer counts for the later finite tests. -/
open Finset
namespace Early.Cover

instance (x : ℕ) (c : Class) : Decidable (Meets x c) := inferInstanceAs (Decidable (x % c.2 = c.1))

def R (S : System) : ℚ := ∑ c ∈ S, (1:ℚ) / c.2
def Exact (S : System) := ∀ x, (S.filter (Meets x)).card = 1

variable {m a M : ℕ} {S : System}

theorem class_card (hm : 0 < m) (ha : a < m) (h : m ∣ M) :
    ((range M).filter fun x => x % m = a).card = M/m := by
  let f := fun i : ℕ => a+i*m
  have he : (range M).filter (fun x => x % m = a) = (range (M/m)).image f := by
    ext x
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hx,he⟩
      refine ⟨x/m,mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr ?_),?_⟩
      · rw [Nat.div_mul_cancel h]; exact mem_range.mp hx
      · rw [show f (x/m) = x%m + m*(x/m) by unfold f; rw [he,mul_comm _ m],Nat.mod_add_div]
    · rintro ⟨i,hi,rfl⟩
      refine ⟨mem_range.mpr ?_,by simp [f,Nat.mod_eq_of_lt ha]⟩
      have ht := Nat.mul_le_mul_right m (show i+1 ≤ M/m from mem_range.mp hi)
      rw [Nat.div_mul_cancel h,Nat.add_mul,one_mul] at ht
      unfold f; omega
  have hi : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hm (Nat.add_left_cancel h)
  rw [he,card_image_of_injective _ hi,card_range]

theorem incidence_count (hv : Valid S) (hd : ∀ c ∈ S, c.2 ∣ M) :
    (∑ x ∈ range M, (S.filter (Meets x)).card) = ∑ c ∈ S, M / c.2 := by
  have he (x : ℕ) : (S.filter (Meets x)).card = ∑ c ∈ S, if Meets x c then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  simp only [he]
  rw [sum_comm]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_boole,Nat.cast_id]
  exact class_card (by have := hv c hc; omega) (hv c hc).2 (hd c hc)

theorem cover_mass (hv : Valid S) (hc : Covers S) (M : ℕ) (hd : ∀ c ∈ S, c.2 ∣ M) :
    M ≤ ∑ c ∈ S, M / c.2 := by
  rw [←incidence_count hv hd]
  have hh (x : ℕ) (_ : x ∈ range M) : 1 ≤ (S.filter (Meets x)).card := by
    obtain ⟨c,hs,he⟩ := hc x
    exact card_pos.mpr ⟨c,mem_filter.mpr ⟨hs,he⟩⟩
  simpa using sum_le_sum hh

theorem proposition_2_3 (hv : Valid S) (hc : Covers S) :
    1 ≤ R S ∧ (R S = 1 ↔ Exact S) := by
  let M := period S
  have hp : 0 < M := hv.period_pos
  have hh (x : ℕ) (_ : x ∈ range M) : 1 ≤ (S.filter (Meets x)).card := by
    obtain ⟨c,hs,he⟩ := hc x
    exact card_pos.mpr ⟨c,mem_filter.mpr ⟨hs,he⟩⟩
  have hu : R S * (M:ℚ) = ↑(∑ x ∈ range M, (S.filter (Meets x)).card) := by
    rw [R,sum_mul,incidence_count hv (fun c hs => divides_period hs),Nat.cast_sum]
    refine sum_congr rfl fun c hs => ?_
    have h : 0 < c.2 := by have := hv c hs; omega
    rw [div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity : (c.2:ℚ) ≠ 0)]
    exact_mod_cast (Nat.div_mul_cancel (divides_period hs)).symm
  have hp' : 0 < (M:ℚ) := by positivity
  constructor
  · rw [←mul_le_mul_iff_of_pos_right hp',one_mul,hu,Nat.cast_le]
    simpa using sum_le_sum hh
  · rw [←mul_left_inj' hp'.ne',hu,one_mul,Nat.cast_inj]
    have he : ∑ _x ∈ range M, (1:ℕ) = M := by simp
    constructor
    · intro h x
      have hy := (sum_eq_sum_iff_of_le hh).mp (he.trans h.symm) (x%M)
        (mem_range.mpr (Nat.mod_lt _ hp))
      have hu : S.filter (Meets x) = S.filter (Meets (x%M)) := by
        refine filter_congr fun c hs => ?_
        unfold Meets
        rw [Nat.mod_mod_of_dvd x (divides_period hs)]
      exact hu ▸ hy.symm
    · intro h
      exact (sum_congr rfl fun x _ => h x).trans he

end Early.Cover
