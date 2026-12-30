import Early.CoverPlan

/-! Count how many classes remain in a single slice x modulo D.
The possible progressions have modulus m / gcd(m,D) in this slice. -/
open Finset
namespace Early.Cover

def credit (D U x : ℕ) (c : Class) :=
  if x % c.2.gcd D = c.1 % c.2.gcd D then U / (c.2 / c.2.gcd D) else 0

variable {S : System} {D U x : ℕ} {c : Class}

theorem slice_bound (hm : 0 < c.2) (hd : c.2 ∣ D*U) (x : ℕ) :
    ((range U).filter fun y => Meets (x+D*y) c).card ≤ credit D U x c := by
  let d := c.2.gcd D
  let n := c.2/d
  have hq : 0 < n := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hm)
  have hu : n ∣ U := by
    have he : D*U ≡ D*0 [MOD c.2] := by simpa [Nat.modEq_zero_iff_dvd] using hd
    exact Nat.modEq_zero_iff_dvd.mp (he.cancel_left_div_gcd hm)
  rcases ((range U).filter fun y => Meets (x+D*y) c).eq_empty_or_nonempty with hz|hne
  · simp [hz]
  obtain ⟨a,ha⟩ := hne
  have ha' := (mem_filter.mp ha).2
  have ht : x % d = c.1 % d := by
    have he : x+D*a ≡ x [MOD d] := by
      have hm : D*a ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
      simpa using (Nat.ModEq.refl x).add hm
    rw [←ha',Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _)]
    exact he.symm
  rw [credit, if_pos ht]
  change _ ≤ U / n
  rw [←class_card hq (Nat.mod_lt a hq) hu]
  refine card_le_card fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, ?_⟩
  have he : x+D*b ≡ x+D*a [MOD c.2] := Eq.trans (mem_filter.mp hb).2 (Eq.symm ha')
  exact ((Nat.ModEq.refl x).add_left_cancel he).cancel_left_div_gcd hm

theorem slice_mass (hv : Valid S) (hc : Covers S) (hd : ∀ c ∈ S, c.2 ∣ D*U) (x : ℕ) :
    U ≤ ∑ c ∈ S, credit D U x c := by
  refine le_trans ?_ (sum_le_sum (fun c h => slice_bound (by have := hv c h; omega) (hd c h) x))
  have he (c : Class) : ((range U).filter fun y => Meets (x+D*y) c).card =
      ∑ y ∈ range U, if Meets (x+D*y) c then 1 else 0 := by rw [sum_boole,Nat.cast_id]
  simp only [he]
  rw [sum_comm]
  have hu (y) (_ : y ∈ range U) : 1 ≤ ∑ c ∈ S, if Meets (x+D*y) c then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    obtain ⟨c,hcs,h⟩ := hc (x+D*y)
    exact card_pos.mpr ⟨c,mem_filter.mpr ⟨hcs,h⟩⟩
  simpa using sum_le_sum hu

end Early.Cover
