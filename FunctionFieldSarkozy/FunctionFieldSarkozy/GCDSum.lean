import FunctionFieldSarkozy.Counting
import FunctionFieldSarkozy.Divisor

/-! The gcd sum in Lemma 11.1 for squarefree denominators. The extra divisor
powers needed for Lemma 6.2 will be bounded uniformly using factors_card. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {N : ℕ} {s d r : K[X]}

def size (r : K[X]) := (Fintype.card K:ℝ)^r.natDegree

@[simp] theorem size_pos (r : K[X]) : 0 < size r := by unfold size; positivity

theorem size_mul (hr : r ≠ 0) (hs : s ≠ 0) : size (r*s) = size r * size s := by
  rw [size,size,size,natDegree_mul hr hs,pow_add]

def divisorPool (r : K[X]) := (factors r).powerset.image (fun S => ∏ p ∈ S, p)

theorem divisorPool_monic (h : s ∈ divisorPool r) : s.Monic := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp h
  apply monic_prod_of_monic
  exact fun p hp => (mem_primes.mp (mem_filter.mp ((mem_powerset.mp hS) hp)).1).2.2

theorem mem_divisorPool (hr : r.Monic) (hs : s.Monic) (hsq : Squarefree s) (hd : s ∣ r) :
    s ∈ divisorPool r := by
  refine mem_image.mpr ⟨factors s,mem_powerset.mpr ?_,factors_product hs hsq⟩
  intro p hp
  obtain ⟨hh,hp'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨primes_mono (natDegree_le_of_dvd hd hr.ne_zero) hh,hp'.trans hd⟩

theorem divisorPool_card (r : K[X]) : (divisorPool r).card ≤ 2^(factors r).card :=
  card_image_le.trans_eq (card_powerset _)

theorem harmonic (K : Type*) [Field K] [Fintype K] (N : ℕ) :
    ∑ s ∈ box K N, 1/size s ≤ ((N:ℝ)+1)*Fintype.card K := by
  let q := (Fintype.card K:ℝ)
  have hq : 0 < q := by unfold q; exact_mod_cast (Fintype.card_pos (α:=K))
  have hh (s : K[X]) (hs : s ∈ box K N) : s.natDegree ∈ range (N+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (mem_box.mp hs))
  rw [← sum_fiberwise_of_maps_to hh]
  apply le_trans (b := ∑ _n ∈ range (N+1), q) _ (by simp [q])
  apply sum_le_sum
  intro n _
  let S := (box K N).filter (fun s => s.natDegree = n)
  have hs : S ⊆ box K n := fun s h => mem_box.mpr (mem_filter.mp h).2.le
  have hc : (S.card:ℝ) ≤ q^(n+1) := by
    unfold q
    exact_mod_cast (card_le_card hs).trans_eq (card_box _ _)
  calc
    _ = ∑ _s ∈ S, 1/q^n := sum_congr rfl (fun _ h => by rw [size,(mem_filter.mp h).2])
    _ = S.card * (1/q^n) := by simp
    _ ≤ q^(n+1) * (1/q^n) := by gcongr
    _ = q := by rw [pow_succ]; field_simp

theorem multiple_harmonic (S : Finset K[X]) (h : ∀ s ∈ S, s ≠ 0 ∧ s.natDegree ≤ N)
    (hd : d ≠ 0) :
    ∑ s ∈ S with d ∣ s, size d/size s ≤ ((N:ℝ)+1)*Fintype.card K := by
  let T := S.filter (fun s => d ∣ s)
  let U := T.image (fun s => s/d)
  have he (s) (hs : s ∈ T) : d*(s/d) = s := EuclideanDomain.mul_div_cancel' hd (mem_filter.mp hs).2
  have hu : U ⊆ box K N := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    have h₀ := h s (mem_filter.mp hs).1
    exact mem_box.mpr ((natDegree_le_of_dvd (Dvd.intro_left d (he s hs)) h₀.1).trans h₀.2)
  apply le_trans _ (harmonic K N)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (by intro i _ _; exact div_nonneg one_pos.le (size_pos _).le))
  apply le_of_eq
  refine sum_bij (fun s _ => s/d) (fun s hs => mem_image_of_mem _ hs) ?_ ?_ ?_
  · intro x hx y hy hxy
    exact (he x hx).symm.trans ((congrArg (d*·) hxy).trans (he y hy))
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact ⟨s,hs,rfl⟩
  · intro s hs
    have hs₀ := (h _ (mem_filter.mp hs).1).1
    have h₀ : s/d ≠ 0 := fun hh => hs₀ ((he s hs).symm.trans (by rw [hh,mul_zero]))
    have hh := size_mul hd h₀
    rw [he s hs] at hh
    rw [hh]
    have := size_pos d
    field_simp

theorem gcd_sum (S : Finset K[X]) (h : ∀ s ∈ S, s ≠ 0 ∧ s.natDegree ≤ N)
    (hr : r.Monic) (hsq : Squarefree r) :
    ∑ s ∈ S, size (GCDMonoid.gcd s r)/size s ≤
      (divisorPool r).card * (((N:ℝ)+1)*Fintype.card K) := by
  let w := fun (d s : K[X]) => if d ∣ s then size d / size s else 0
  have hw (d s : K[X]) : 0 ≤ w d s := by
    unfold w
    split
    · exact div_nonneg (size_pos _).le (size_pos _).le
    · exact le_rfl
  calc
    _ ≤ ∑ s ∈ S, ∑ d ∈ divisorPool r, w d s := by
      apply sum_le_sum
      intro s _
      let g := GCDMonoid.gcd s r
      have hg : g ≠ 0 := ne_zero_of_dvd_ne_zero hr.ne_zero (gcd_dvd_right _ _)
      have hd : normalize g ∣ r := normalize_dvd_iff.mpr (gcd_dvd_right _ _)
      have hm := mem_divisorPool hr (monic_normalize hg) (hsq.squarefree_of_dvd hd) hd
      apply le_trans _ (single_le_sum (fun d _ => hw d s) hm)
      have he : (normalize g).natDegree = g.natDegree := by
        simp only [natDegree,degree_normalize]
      unfold w
      rw [if_pos (normalize_dvd_iff.mpr (show g ∣ s from gcd_dvd_left _ _)),size, size, size, he]
    _ = ∑ d ∈ divisorPool r, ∑ s ∈ S, w d s := sum_comm
    _ ≤ ∑ _d ∈ divisorPool r, ((N:ℝ)+1)*Fintype.card K := by
      apply sum_le_sum
      intro d hd
      unfold w
      rw [← sum_filter]
      exact multiple_harmonic S h (divisorPool_monic hd).ne_zero
    _ = _ := by simp

end
end FunctionFieldSarkozy.Paper
