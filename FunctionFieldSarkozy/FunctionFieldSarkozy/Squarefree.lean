import FunctionFieldSarkozy.Residues

/-! All squarefree frequencies of denominator degree at most R occur in the expansion. -/
namespace FunctionFieldSarkozy.Paper
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {R : ℕ}

def primorial (K : Type*) [Field K] [Fintype K] (R : ℕ) := ∏ p ∈ primes K R, p

theorem primorial_eq (K : Type*) [Field K] [Fintype K] (R : ℕ) :
    primorial K R = ∏ p : primes K R, p.val := (prod_attach _ id).symm

theorem primorial_monic (K : Type*) [Field K] [Fintype K] (R : ℕ) :
    (primorial K R).Monic :=
  monic_prod_of_monic _ _ fun _ h => (mem_primes.mp h).2.2

theorem primorial_squarefree (K : Type*) [Field K] [Fintype K] (R : ℕ) :
    Squarefree (primorial K R) := by
  rw [primorial_eq]
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · exact fun _ _ _ _ h => (coprime_primes h).isRelPrime
  · exact fun p _ => (mem_primes.mp p.property).2.1.squarefree

theorem modulus_dvd_primorial (v : LocalTuple K R) : modulus v ∣ primorial K R := by
  rw [primorial_eq,modulus]
  apply prod_dvd_prod_of_dvd
  intro p _
  split
  · exact one_dvd _
  · exact dvd_refl _

theorem active_iff (v : LocalTuple K R) (p : primes K R) :
    p.val ∣ modulus v ↔ v p ≠ 1 := by
  constructor
  · intro hd he
    have hcop : IsCoprime p.val (modulus v) := by
      apply IsCoprime.prod_right
      intro q _
      split
      · exact isCoprime_one_right
      next hn => exact coprime_primes (fun h => hn (h ▸ he))
    exact (mem_primes.mp p.property).2.1.not_isUnit (hcop.isUnit_of_dvd hd)
  · intro h
    have hp := dvd_prod_of_mem (fun p => if v p = 1 then (1:K[X]) else p.val) (mem_univ p)
    rw [if_neg h] at hp
    exact hp

theorem dvd_primorial {r : K[X]} (hm : r.Monic) (hs : Squarefree r) (hd : r.natDegree ≤ R) :
    r ∣ primorial K R := by
  let S := (normalizedFactors r).toFinset
  have he : ∏ p ∈ S, p = (normalizedFactors r).prod := by
    have hh := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
    change (S.val.map id).prod = _
    simp only [S,Multiset.toFinset_val,hh.dedup,Multiset.map_id]
  have ht : S ⊆ primes K R := by
    intro p hp
    obtain ⟨hi,hp',h⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp
      (Multiset.mem_toFinset.mp hp)
    exact mem_primes.mpr ⟨(natDegree_le_of_dvd h hm.ne_zero).trans hd,hi,hp'⟩
  rw [prod_normalizedFactors_eq hm.ne_zero,hm.normalize_eq_self] at he
  exact he ▸ (prod_dvd_prod_of_subset _ _ id ht)

omit [Fintype K] in
theorem periodic_ext {g : K[X]} (hg : g ≠ 0) {χ θ : AddChar K[X] ℂ}
    (hχ : ∀ f, χ (g*f) = 1) (hθ : ∀ f, θ (g*f) = 1)
    (he : pairing g.natDegree χ 1 = pairing g.natDegree θ 1) : χ = θ := by
  apply AddChar.ext
  intro f
  have hf : f%g ∈ degreeLT K g.natDegree :=
    mem_degreeLT.mpr ((degree_mod_lt f hg).trans_le degree_le_natDegree)
  have hh := DFunLike.congr_fun he (⟨f%g,hf⟩ : degreeLT K g.natDegree)
  change χ (1*(f%g)) = θ (1*(f%g)) at hh
  rw [one_mul] at hh
  calc
    χ f = χ (f%g + g*(f/g)) := by rw [EuclideanDomain.mod_add_div]
    _ = θ (f%g + g*(f/g)) := by rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,hh,hχ,hθ]
    _ = θ f := by rw [EuclideanDomain.mod_add_div]

theorem tuple_card (K : Type*) [Field K] [Fintype K] (R : ℕ) :
    Fintype.card (LocalTuple K R) = (Fintype.card K)^(primorial K R).natDegree := by
  rw [primorial_eq,natDegree_prod _ _ (fun p _ => (mem_primes.mp p.property).2.1.ne_zero)]
  unfold LocalTuple
  rw [Fintype.card_pi]
  simp only [AddChar.card_eq,res_card,prod_pow_eq_pow_sum]

set_option maxHeartbeats 900000 in
theorem combined_surjective {χ : AddChar K[X] ℂ}
    (hχ : ∀ f, χ (primorial K R * f) = 1) : ∃ v : LocalTuple K R, combined v = χ := by
  let g := primorial K R
  have hg : g ≠ 0 := (primorial_monic K R).ne_zero
  have h (v : LocalTuple K R) : ∀ f, combined v (g*f) = 1 :=
    ((denominator_combined v).2 g).mpr (modulus_dvd_primorial v)
  let e := (degreeLTEquiv K g.natDegree).toEquiv
  let : Fintype (degreeLT K g.natDegree) := Fintype.ofEquiv _ e.symm
  let F := fun v : LocalTuple K R => pairing g.natDegree (combined v) 1
  have hi : Function.Injective F := fun v w he =>
    combined_injective (periodic_ext hg (h v) (h w) he)
  have hbij : Function.Bijective F := by
    apply (Fintype.bijective_iff_injective_and_card F).mpr
    refine ⟨hi,?_⟩
    rw [tuple_card,AddChar.card_eq,Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin]
  obtain ⟨v,hv⟩ := hbij.2 (pairing g.natDegree χ 1)
  exact ⟨v,periodic_ext hg (h v) hχ hv⟩

theorem has_tuple {χ : AddChar K[X] ℂ} {r : K[X]} (hr : Denominator χ r)
    (hs : Squarefree r) (hd : r.natDegree ≤ R) : ∃ v : LocalTuple K R, combined v = χ :=
  combined_surjective ((hr.2 _).mpr (dvd_primorial hr.1 hs hd))

end
end FunctionFieldSarkozy.Paper
