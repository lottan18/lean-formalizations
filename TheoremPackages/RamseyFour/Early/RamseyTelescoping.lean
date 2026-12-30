import Early.RamseyCount

/-! Normalization in the proof of Theorem 3.8. There is an exact
telescoping identity for the summands in (7), which avoids passing
through Stirling's formula, the Taylor estimates and the Riemann sum.
For n = r−j the summand is survival n − survival (n+1).
Combinatorially, survival n is the proportion of the words of length
rd, with d copies of each color, ending in n distinct colors. -/

noncomputable section
open Finset
namespace Early.Ramsey
variable {r n d : ℕ}

def survival (r d n : ℕ) : ℝ :=
  if n ≤ r then fact r / fact (r-n) * (d:ℝ)^n * fact (r*d-n) / fact (r*d) else 0

lemma survival_zero (r d : ℕ) : survival r d 0 = 1 := by
  simp [survival,(fact_pos r).ne',(fact_pos (r*d)).ne']

lemma rd_gt (hd : 2 ≤ d) (hr : 0 < r) (hn : n ≤ r) : n < r*d := by
  nlinarith

lemma survival_step (hd : 2 ≤ d) (hr : 0 < r) (hn : n ≤ r) :
    survival r d (n+1) = survival r d n * ((d:ℝ)*(r-n:ℕ))/(r*d-n:ℕ) := by
  have hm := rd_gt hd hr hn
  rw [survival,survival,if_pos hn]
  rcases eq_or_lt_of_le hn with he|he
  · subst n
    rw [if_neg (by omega)]
    simp
  rw [if_pos (show n+1 ≤ r from he),fact_pred (show 0 < r-n by omega),
    fact_pred (show 0 < r*d-n by omega),Nat.sub_add_eq,Nat.sub_add_eq,pow_succ]
  have h₁ : 0 < ((r-n:ℕ):ℝ) := by exact_mod_cast (show 0 < r-n by omega)
  have h₂ : 0 < ((r*d-n:ℕ):ℝ) := by exact_mod_cast (show 0 < r*d-n by omega)
  field_simp

lemma survival_drop (hd : 2 ≤ d) (hr : 0 < r) (hn : n ≤ r) :
    survival r d n - survival r d (n+1) =
      survival r d n * n * ((d:ℝ)-1)/(r*d-n:ℕ) := by
  have hm := rd_gt hd hr hn
  rw [survival_step hd hr hn]
  have h₂ : 0 < ((r*d-n:ℕ):ℝ) := by exact_mod_cast (show 0 < r*d-n by omega)
  field_simp
  rw [Nat.cast_sub hn,Nat.cast_sub hm.le,Nat.cast_mul]
  ring

lemma choose_fact (hn : n ≤ r) :
    (r.choose n:ℝ) * fact n = fact r / fact (r-n) := by
  rw [eq_div_iff (fact_pos _).ne']
  unfold fact
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn

lemma branchPaths_scale (hd : 2 ≤ d) (hn : n ≤ r) (hn' : 1 ≤ n) :
    branchPaths r d n * (fact d)^r =
      fact (r*d-n-1)*((d:ℝ)-1)*(d:ℝ)^n := by
  have hd' : 0 < d := by omega
  have he : fact (d-2) * ((d:ℝ)-1) = fact (d-1) := by
    rw [fact_pred (by omega : 0 < d-1),Nat.cast_sub hd',Nat.cast_one,mul_comm]
    rfl
  have hf : (fact d)^r =
      (fact d)^(r-n)*(fact (d-2)*fact (d-1)^(n-1))*((d:ℝ)-1)*(d:ℝ)^n := by
    calc
      _ = (fact d)^(r-n) * (fact d)^n := by rw [← pow_add,Nat.sub_add_cancel hn]
      _ = (fact d)^(r-n) * ((d:ℝ)^n * (fact (d-1))^n) := by
        rw [← mul_pow,← fact_pred hd']
      _ = _ := by
        have h : fact (d-1)^n = fact (d-2)*((d:ℝ)-1)*fact (d-1)^(n-1) := by
          rw [he,← pow_succ',Nat.sub_add_cancel hn']
        rw [h]
        ring
  have h₁ := fact_pos d
  have h₂ := fact_pos (d-2)
  have h₃ := fact_pos (d-1)
  rw [branchPaths,hf]
  field_simp

lemma normalized_multiplicity (hd : 2 ≤ d) (hn : n ≤ r) (hn' : 1 ≤ n) :
    multiplicity r d n * fact n =
      diagonalCoeff r d * (survival r d n - survival r d (n+1)) := by
  have hr := hn'.trans hn
  have hm := rd_gt hd hr hn
  have he := branchPaths_scale hd hn hn'
  have hf := fact_pos (r*d)
  have hg := fact_pos d
  have h₂ : 0 < ((r*d-n:ℕ):ℝ) := by exact_mod_cast (show 0 < r*d-n by omega)
  calc
    _ = (r.choose n:ℝ)*fact n*n*branchPaths r d n := by unfold multiplicity; ring
    _ = fact r / fact (r-n) * n *
        (fact (r*d-n-1)*((d:ℝ)-1)*(d:ℝ)^n/(fact d)^r) := by
      rw [choose_fact hn,← he,mul_div_cancel_right₀ _ (by positivity)]
    _ = _ := by
      rw [survival_drop hd hr hn,survival,if_pos hn,diagonalCoeff,fact_pred
        (show 0 < r*d-n by omega)]
      field_simp

lemma mass_sum (hd : 2 ≤ d) (hn : n ≤ r) (hn' : 1 ≤ n) :
    ∑ m ∈ Icc n r, multiplicity r d m * fact m =
      diagonalCoeff r d * survival r d n := by
  have he (m : ℕ) (hm : m ∈ Icc n r) := normalized_multiplicity hd (mem_Icc.mp hm).2
    (hn'.trans (mem_Icc.mp hm).1)
  rw [sum_congr rfl he,← mul_sum]
  have hu : Icc n r = Ico n (r+1) := by ext m; simp
  rw [hu]
  have hs := sum_Ico_sub (survival r d) (show n ≤ r+1 by omega)
  have hz : survival r d (r+1) = 0 := by simp [survival]
  rw [sum_sub_distrib,hz] at hs
  rw [sum_sub_distrib]
  congr 1
  linarith

end Early.Ramsey
