import GroupIntersective.Periodic
import GroupIntersective.Dimension

/-! Equation (A.3). Count forbidden classes after the affine change
of variables, combine their prime-power moduli by CRT, and sum the
errors of the counts on an interval. -/
noncomputable section
open Finset Polynomial
open scoped Classical
namespace GroupIntersective.Sieve

def width (f : ℤ[X]) (U : ℝ) (q p : ℕ) := if active f U q p then j f p else 0

variable {f : ℤ[X]} {U : ℝ} {q : ℕ}

theorem forbidden_prime (hcomp : Complete f U q) (b : ℤ) {p : ℕ} (hp : p.Prime) :
    ∃ T : Finset (ZMod (p ^ gamma f p)), T.card = width f U q p ∧
      ∀ m : ℤ, (m:ZMod (p ^ gamma f p)) ∈ T ↔ m ∈ E f U q b p := by
  by_cases ha : active f U q p
  · let : NeZero p := ⟨hp.ne_zero⟩
    let M := p ^ gamma f p
    have hn : ¬p ∣ q := fun hd => ha.2 (hcomp p (mem_smallPrimes.mpr ⟨hp,ha.1⟩) hd)
    have hq : IsUnit (q:ZMod M) := (ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right _)
    let e := hq.unit.mulLeft.trans (Equiv.addLeft (b:ZMod M))
    refine ⟨(rootsMod (derivative f) M).map e.symm.toEmbedding,?_,?_⟩
    · rw [card_map,width,if_pos ha,j_eq _ hp]
    intro m
    have he : e (m:ZMod M) = ((b + (q:ℤ)*m:ℤ):ZMod M) := by
      push_cast
      rfl
    rw [mem_map_equiv,Equiv.symm_symm,he,rootsMod,mem_filter,cast_eval_iff]
    simp [E,ha,M]
  · exact ⟨∅,by simp [width,ha],by simp [E,ha]⟩

theorem forbidden_classes (hcomp : Complete f U q) (b : ℤ)
    {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∃ T : Finset (ZMod (∏ p ∈ s, p ^ gamma f p)),
      T.card = (∏ p ∈ s, width f U q p) ∧
      ∀ m : ℤ, (m:ZMod (∏ p ∈ s, p ^ gamma f p)) ∈ T ↔ ∀ p ∈ s, m ∈ E f U q b p := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨univ,by simp,fun _ => iff_of_true (mem_univ _) (by simp)⟩
  | @insert p s hp ih =>
    have hpr := hs p (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime := fun r hr => hs r (mem_insert_of_mem hr)
    obtain ⟨T,hT,ht⟩ := forbidden_prime hcomp b hpr
    obtain ⟨S,hS,hsS⟩ := ih hs'
    let M := p ^ gamma f p
    let N := ∏ r ∈ s, r ^ gamma f r
    have hmn : M.Coprime N := Nat.Coprime.prod_right fun r hr =>
      Nat.coprime_pow_primes _ _ hpr (hs' r hr) (by rintro rfl; contradiction)
    let e := (ZMod.chineseRemainder hmn).toEquiv
    rw [prod_insert hp,prod_insert hp]
    refine ⟨(T ×ˢ S).map e.symm.toEmbedding,by rw [card_map,card_product,hT,hS],?_⟩
    intro m
    have he : e (m:ZMod (M*N)) = ((m:ZMod M),(m:ZMod N)) := by
      change ZMod.chineseRemainder hmn _ = _
      rw [_root_.map_intCast]
      exact Prod.ext (map_intCast (RingHom.fst (ZMod M) (ZMod N)) m)
        (map_intCast (RingHom.snd (ZMod M) (ZMod N)) m)
    rw [mem_map_equiv,Equiv.symm_symm,he,mem_product,ht,hsS,forall_mem_insert]

theorem primeMass_ratio (f : ℤ[X]) (U : ℝ) (q d : ℕ) :
    primeMass (g f U q) d =
      ((∏ p ∈ d.primeFactors, width f U q p:ℕ):ℝ) /
      ((∏ p ∈ d.primeFactors, p ^ gamma f p:ℕ):ℝ) := by
  rw [primeMass,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro p _
  unfold g width
  split <;> simp

theorem equation_A_3 (hcomp : Complete f U q) (b : ℤ) (d : ℕ)
    {v u : ℝ} (hvu : v ≤ u) :
    |(((spanI v u).filter (joint (E f U q b) d)).card:ℝ) - (u-v) * primeMass (g f U q) d|
      ≤ ((∏ p ∈ d.primeFactors, j f p:ℕ):ℝ) := by
  obtain ⟨T,hT,ht⟩ := forbidden_classes hcomp b
    (s:=d.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  let M := ∏ p ∈ d.primeFactors, p ^ gamma f p
  have hM : 0 < M := prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have he : (spanI v u).filter (joint (E f U q b) d) =
      (spanI v u).filter (fun n : ℤ => (n:ZMod M) ∈ T) := by
    ext n
    rw [mem_filter,mem_filter,ht,joint]
  rw [he,primeMass_ratio,← hT]
  apply (classes_count hM T hvu).trans
  rw [hT,Nat.cast_le]
  apply prod_le_prod'
  intro p _
  unfold width
  split <;> omega

end GroupIntersective.Sieve
