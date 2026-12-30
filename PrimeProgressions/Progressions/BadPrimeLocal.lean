import Progressions.BadPrimeFactors

/-! Local densities for the W-tricked translated linear forms. A nonempty
system has at most one solution modulo p for primes not dividing W. A
collision-free system with two or more forms has none. -/

open Finset Real PrimeLattice.IndependentBases

noncomputable section
namespace Progressions.Selberg

open PrimeLattice.TerminalBoxes
variable {α : Type} [Fintype α] [DecidableEq α] {W b p : ℕ} {h : α → ℤ}

omit [Fintype α] [DecidableEq α] in
theorem density_empty (hp : p.Prime) (W b : ℕ) (h : α → ℤ) :
    localDensity W b h p ∅ = 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  simp [localDensity,average_const]

omit [Fintype α] [DecidableEq α] in
theorem density_small (hp : p.Prime) (hw : p ∣ W) (hb : Nat.Coprime b W)
    (h : α → ℤ) {S : Finset α} (hs : S.Nonempty) : localDensity W b h p S = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hn : ¬ p ∣ b := by
    intro hd
    exact hp.not_dvd_one (hb.gcd_eq_one ▸ Nat.dvd_gcd hd hw)
  obtain ⟨i,hi⟩ := hs
  have hx (x : Fin p) : ¬∀ j ∈ S, (p:ℤ) ∣ W * (x.val + h j) + b := by
    intro hz
    have hd := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hw) ((x.val:ℤ)+h i)
    exact hn (Int.natCast_dvd_natCast.mp ((dvd_add_right hd).mp (hz i hi)))
  simp only [localDensity,if_neg (hx _),average_const]

theorem single_solution (hp : p.Prime) (hw : ¬p ∣ W) (b : ℕ) (r : ℤ) :
    ∃ y : Fin p, ∀ x : Fin p, (p:ℤ) ∣ W * (x.val + r) + b ↔ x = y := by
  let : Fact p.Prime := ⟨hp⟩
  have hW : (W : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff W p).mp hw
  let z : ZMod p := (-b:ZMod p)/W - r
  refine ⟨⟨z.val,ZMod.val_lt z⟩,?_⟩
  intro x
  have he : (x.val : ZMod p) = z ↔ x = (⟨z.val,ZMod.val_lt z⟩ : Fin p) := by
    constructor
    · intro hx
      apply Fin.ext
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt] using congrArg ZMod.val hx
    · intro hx
      subst x
      exact ZMod.natCast_zmod_val _
  rw [← he,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_mul,Int.cast_add,
    Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,add_eq_zero_iff_eq_neg]
  unfold z
  rw [eq_sub_iff_add_eq,eq_div_iff hW,mul_comm]

omit [Fintype α] [DecidableEq α] in
theorem density_single (hp : p.Prime) (hw : ¬p ∣ W) (b : ℕ) (h : α → ℤ) (i : α) :
    localDensity W b h p {i} = (p:ℝ)⁻¹ := by
  obtain ⟨y,hy⟩ := single_solution hp hw b (h i)
  simp [localDensity,average,hy,one_div]

omit [Fintype α] [DecidableEq α] in
theorem density_le (hp : p.Prime) (hw : ¬p ∣ W) (b : ℕ) (h : α → ℤ)
    {S : Finset α} (hs : S.Nonempty) : localDensity W b h p S ≤ (p:ℝ)⁻¹ := by
  obtain ⟨i,hi⟩ := hs
  rw [← density_single hp hw b h i]
  apply average_mono
  intro x
  simp only [mem_singleton,forall_eq]
  split
  · next hall => rw [if_pos (hall i hi)]
  · split <;> norm_num

omit [Fintype α] [DecidableEq α] in
theorem density_nonneg (W b p : ℕ) (h : α → ℤ) (S : Finset α) :
    0 ≤ localDensity W b h p S := by
  apply average_nonneg
  intro x
  split <;> norm_num

omit [Fintype α] [DecidableEq α] in
theorem density_multiple (hp : p.Prime) (hw : ¬p ∣ W) (b : ℕ) (hh : ¬collide p h)
    {S : Finset α} (hs : 1 < S.card) : localDensity W b h p S = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hs)
  obtain ⟨j,hj,hji⟩ := exists_mem_ne hs i
  have hx (x : Fin p) : ¬∀ l ∈ S, (p:ℤ) ∣ W * (x.val + h l) + b := by
    intro hall
    have hd := dvd_sub (hall j hj) (hall i hi)
    rw [add_sub_add_right_eq_sub,← mul_sub,add_sub_add_left_eq_sub] at hd
    have he := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd
    exact hh ⟨j,i,hji,he.resolve_left (mt Int.natCast_dvd_natCast.mp hw)⟩
  simp only [localDensity,if_neg (hx _),average_const]

theorem density_good (hp : p.Prime) (hw : ¬p ∣ W) (b : ℕ) (hh : ¬collide p h)
    (S : Finset α) :
    (localDensity W b h p S : ℂ) = (if S = ∅ then 1 else 0) +
      ∑ i, if S = {i} then (p:ℂ)⁻¹ else 0 := by
  by_cases hs : S = ∅
  · simp [hs,density_empty hp]
  by_cases h1 : S.card = 1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp h1
    simp [density_single hp hw]
  have h2 : 1 < S.card := by
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
    omega
  have hn (i : α) : S ≠ {i} := by intro he; exact h1 (by rw [he,card_singleton])
  simp only [density_multiple hp hw b hh h2,if_neg hs,if_neg (hn _),Complex.ofReal_zero,
    sum_const_zero,add_zero]

end Progressions.Selberg

