import Early.CoverPrime

/-! A fast rejection when at most two moduli survive the removal
of p-multiples. Apply the reciprocal-sum test in each of the p parts,
counting each new modulus only up to the amount still required. -/
open Finset
namespace Early.Cover

variable {p U W : ℕ} {S : System}

theorem base_mass (U : ℕ) (hd : Distinct S) (hl : high S 3) (hb : S.card ≤ 2) :
    ∑ c ∈ S, U/c.2 ≤ U/3 + U/4 := by
  let F := (S.filter fun c => c.2=3)
  have hF : F.card ≤ 1 := card_le_one.mpr fun x hx y hy => hd
    (mem_filter.mp hx).1 (mem_filter.mp hy).1 ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have he (c : Class) (hc : c ∈ S) :
      U/c.2 ≤ U/4 + (if c.2=3 then U/3-U/4 else 0) := by
    have := hl c hc
    split
    next h => rw [h]; omega
    next h => exact (Nat.div_le_div_left (by omega : 4 ≤ c.2) (by decide)).trans (by omega)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  have hu := Nat.mul_le_mul_right (U/4) hb
  have hv := Nat.mul_le_mul_right (U/3-U/4) hF
  unfold F at hv
  omega

private theorem clipped (F : Class → ℕ) (h : W ≤ ∑ c ∈ S, F c) :
    W ≤ ∑ c ∈ S, min W (F c) := by
  by_cases he : ∃ c ∈ S, W ≤ F c
  · obtain ⟨c,hc,hu⟩ := he
    exact (min_eq_left hu).symm.le.trans (single_le_sum (f := fun c => min W (F c))
      (fun _ _ => Nat.zero_le _) hc)
  · push Not at he
    exact h.trans (sum_le_sum fun i hi => le_min (he i hi).le le_rfl)

theorem slice_prime_mass (hp : p.Prime) (hv : Valid S) (hc : Covers S) (hd : divides S (p*U))
    {y : ℕ} (hy : y < p) :
    U ≤ (∑ c ∈ top p S with c.1%p=y, U/(c.2/p)) + (∑ c ∈ base p S, U/c.2) := by
  have hu := slice_mass hv hc hd y
  unfold top base
  rw [←sum_filter_add_sum_filter_not S (fun c => p ∣ c.2)] at hu
  refine hu.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · rw [sum_filter (p := fun c : Class => c.1%p=y)]
    refine sum_congr rfl fun c hc => ?_
    rw [credit,Nat.gcd_eq_right (mem_filter.mp hc).2,Nat.mod_eq_of_lt hy]
    simp [eq_comm]
  · refine sum_congr rfl fun c hc => ?_
    simp [credit,Nat.mod_one,(hp.coprime_iff_not_dvd.mpr (mem_filter.mp hc).2).symm.gcd_eq_one]

theorem capacity (hp : p.Prime) (hu : 0 < U) (hv : Valid S) (hc : Covers S)
    (hd : divides S (p*U)) (hs : Distinct S) (hl : high S 3)
    (hb : (base p S).card ≤ 2) (hw : W + U/3 + U/4 ≤ U) :
    p*W ≤ ∑ d ∈ divisors U, min W (U/d) := by
  have he (y : ℕ) (hy : y ∈ range p) :
      W ≤ ∑ c ∈ top p S with c.1%p=y, min W (U/(c.2/p)) := by
    have hx := slice_prime_mass hp hv hc hd (mem_range.mp hy)
    have h := base_mass U (hs.mono (base_subset p S))
      (fun c h => hl c (base_subset p S h)) hb
    exact clipped (fun c => U/(c.2/p)) (by omega)
  have hx := sum_le_sum he
  have hm (c : Class) (_ : c ∈ top p S) : c.1%p ∈ range p :=
    mem_range.mpr (Nat.mod_lt _ hp.pos)
  rw [sum_const,card_range,smul_eq_mul,sum_fiberwise_of_maps_to hm] at hx
  have hz : (top p S).image (fun c => c.2/p) ⊆ divisors U := by
    intro d h
    obtain ⟨c,ht,rfl⟩ := mem_image.mp h
    exact (mem_divisors hu).mpr (reduced_divides hp.pos hd c ht)
  refine le_trans ?_ (sum_le_sum_of_subset hz)
  rw [sum_image (reduced_injective hs p)]
  exact hx

end Early.Cover
