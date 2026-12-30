import FunctionFieldSarkozy.Sift

/-! Coefficientwise Euler product for the Hayes character. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {ℓ n N : ℕ} {r : K[X]}

theorem weight_product (ν : AddChar (Classes r ℓ) ℂ) (P : ℂ[X])
    (h : ∀ k ≤ N, P.coeff k = weight ν k ∅)
    (S : Finset K[X]) (hs : ∀ p ∈ S, Irreducible p ∧ p.Monic) :
    ∀ k ≤ N, ((∏ p ∈ S, factor p.natDegree (dir ν p))*P).coeff k = weight ν k S := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert p S hp ih =>
    have ht (g) (hg : g ∈ S) := hs g (mem_insert_of_mem hg)
    obtain ⟨hi,hm⟩ := hs p (mem_insert_self _ _)
    intro k hk
    rw [prod_insert hp,mul_assoc,weight_insert hi hm ht hp]
    rw [factor,sub_mul,one_mul,coeff_sub,ih ht k hk,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    split
    · rw [ih ht _ (by omega)]
    · rw [mul_zero]

theorem weight_zero (ν : AddChar (Classes r ℓ) ℂ)
    {S : Finset K[X]} (hs : ∀ p ∈ S, Irreducible p) :
    weight ν 0 S = 1 := by
  have he : sift K 0 S = {1} := by
    ext f
    rw [mem_sift,mem_singleton]
    constructor
    · exact fun h => eq_one_of_monic_natDegree_zero h.1 h.2.1
    rintro rfl
    exact ⟨monic_one,natDegree_one,fun p hp hd => (hs p hp).not_isUnit (isUnit_of_dvd_one hd)⟩
  rw [weight,he,sum_singleton,dir_one]

theorem weight_all (ν : AddChar (Classes r ℓ) ℂ) (hn : n ≤ N) :
    weight ν n (primes K N) = (1:ℂ[X]).coeff n := by
  by_cases h : n = 0
  · rw [h,weight_zero ν (fun _ hp => (mem_primes.mp hp).2.1),coeff_one,if_pos rfl]
  have he : sift K n (primes K N) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro f hf
    obtain ⟨hm,hd,ha⟩ := mem_sift.mp hf
    have hu : ¬IsUnit f := fun hh => h (by rw [← hd,hm.eq_one_of_isUnit hh,natDegree_one])
    obtain ⟨p,hp,hi,hpf⟩ := exists_monic_irreducible_factor f hu
    exact ha p (mem_primes.mpr ⟨(natDegree_le_of_dvd hpf hm.ne_zero).trans (hd.trans_le hn),hi,hp⟩) hpf
  rw [weight,he,sum_empty,coeff_one,if_neg h]

theorem euler_level (ν : AddChar (Classes r ℓ) ℂ) (hn : n ≤ N) :
    ∏ p ∈ primes K N with p.natDegree = n, factor p.natDegree (dir ν p) =
      ∏ p : unitsAt r n, factor n (ν (label ℓ p)) := by
  have he : (primes K N).filter (fun p => p.natDegree = n) = irreducibles K n := by
    ext p
    simp only [mem_filter,mem_primes,irreducibles]
    exact ⟨fun h => ⟨⟨h.2.le,h.1.2⟩,h.2⟩,fun h => ⟨⟨h.2.trans_le hn,h.1.2⟩,h.2⟩⟩
  rw [he]
  have ht : ∏ p ∈ unitsAt r n, factor p.natDegree (dir ν p) =
      ∏ p ∈ irreducibles K n, factor p.natDegree (dir ν p) := by
    apply prod_subset unitsAt_subset
    intro p hp h
    have hn : ¬IsUnit (AdjoinRoot.mk r p) := fun hu => h (mem_filter.mpr ⟨hp,hu⟩)
    simp [dir,hn,factor]
  rw [← ht,← prod_attach (unitsAt r n) (fun p => factor p.natDegree (dir ν p))]
  refine prod_congr rfl fun p _ => ?_
  obtain ⟨hp,hu⟩ := mem_filter.mp p.property
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  rw [hd,dir,dif_pos ⟨(mem_primes.mp hp).2.2,hu⟩]
  rfl

theorem euler_product (ν : AddChar (Classes r ℓ) ℂ) (P : ℂ[X])
    (h : ∀ k, P.coeff k = weight ν k ∅) (N : ℕ) :
    (X:ℂ[X])^(N+1) ∣ inverseEuler ν N * P - 1 := by
  have he : inverseEuler ν N = ∏ p ∈ primes K N, factor p.natDegree (dir ν p) := by
    have hd (p) (hp : p ∈ primes K N) : p.natDegree ∈ Icc 1 N := by
      exact mem_Icc.mpr ⟨(mem_primes.mp hp).2.1.natDegree_pos,(mem_primes.mp hp).1⟩
    rw [inverseEuler,← prod_fiberwise_of_maps_to hd]
    exact prod_congr rfl fun k hk => (euler_level ν (mem_Icc.mp hk).2).symm
  rw [he,X_pow_dvd_iff]
  intro n hn
  have hl : n ≤ N := by omega
  rw [coeff_sub,weight_product ν P (fun k (_ : k ≤ N) => h k)
    _ (fun p hp => (mem_primes.mp hp).2) n hl,weight_all ν hl,sub_self]

end
end FunctionFieldSarkozy.Paper.Hayes
