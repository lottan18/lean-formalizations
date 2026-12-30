import LottTheorems.Cubes.Ramanujan
import LottTheorems.Cubes.LocalAverage
import LottTheorems.Cubes.MixedFactor
import LottTheorems.Cubes.DivisorCubicMean

/-! # The orthogonal expansion in (17)–(19)

Fan–Lott–Magyar–Matolcsi–Ruzsa, *On the van der Corput property for cubes*.
Primitive characters with different reduced denominators cannot coincide.
The resulting orthogonal basis has one vector for each valuation shell.
-/

namespace LottTheorems.Cubes
noncomputable section
open Finset
open scoped ComplexConjugate

private theorem phase_as_character {d M : ℕ} [NeZero M] (hd : d ∣ M) (r n : ℕ) :
    linearPhase ((r:ℝ)/d) n =
      ZMod.stdAddChar ((n : ZMod M) * ((r * (M/d) : ℕ) : ZMod M)) := by
  rw [← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, linearPhase]
  congr 1
  have hd' : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd (NeZero.pos M)).ne'
  have e : ((M/d : ℕ) : ℂ) * d = M := by exact_mod_cast Nat.div_mul_cancel hd
  have hM : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hd₀ : (d:ℂ) ≠ 0 := by exact_mod_cast hd'
  push_cast
  field_simp [hM, hd₀]
  rw [← e]
  ring

/-- Equality of reduced frequencies in the common group forces equality
of both numerator and denominator. -/
private theorem reduced_frequency_eq {d e M r s : ℕ} [NeZero M]
    (hd : d ∣ M) (he : e ∣ M)
    (hr : r ∈ (range d).filter (d.Coprime ·))
    (hs : s ∈ (range e).filter (e.Coprime ·)) :
    ((r * (M/d) : ℕ) : ZMod M) = ((s * (M/e) : ℕ) : ZMod M) ↔ d = e ∧ r = s := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl,rfl⟩; rfl⟩
  have lt {x y : ℕ} (hy : y ∣ M) (hx : x ∈ range y) : x * (M/y) < M := by
    have hy' : 0 < M/y := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hy)
      (Nat.pos_of_dvd_of_pos hy (NeZero.pos _))
    exact (Nat.mul_lt_mul_of_pos_right (mem_range.mp hx) hy').trans_eq (Nat.mul_div_cancel' hy)
  obtain ⟨hr, hcr⟩ := mem_filter.mp hr
  obtain ⟨hs, hcs⟩ := mem_filter.mp hs
  have h' := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (lt hd hr) (lt he hs)
  have hcross : r * e = s * d := by
    apply Nat.eq_of_mul_eq_mul_right (NeZero.pos M)
    calc
      r * e * M = r * (M/d) * d * e := by
        rw [mul_assoc r (M/d), Nat.div_mul_cancel hd]; ring
      _ = s * (M/e) * e * d := by rw [h']; ring
      _ = s * d * M := by rw [mul_assoc s (M/e), Nat.div_mul_cancel he]; ring
  have hde := Nat.dvd_antisymm
    (hcr.dvd_of_dvd_mul_left (hcross.symm ▸ dvd_mul_left d s : d ∣ r * e))
    (hcs.dvd_of_dvd_mul_left (hcross ▸ dvd_mul_left e r : e ∣ s * d))
  subst e
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos hd (NeZero.pos M)) hcross⟩

private theorem phase_pair_sum {d e M r s : ℕ} [NeZero M] (hd : d ∣ M) (he : e ∣ M)
    (hr : r ∈ (range d).filter (d.Coprime ·))
    (hs : s ∈ (range e).filter (e.Coprime ·)) :
    (∑ n ∈ range M, linearPhase ((r:ℝ)/d) n * conj (linearPhase ((s:ℝ)/e) n)) =
      if d = e ∧ r = s then (M:ℂ) else 0 := by
  let a := ((r * (M/d) : ℕ) : ZMod M)
  let b := ((s * (M/e) : ℕ) : ZMod M)
  have hsum : ∑ n ∈ range M, ZMod.stdAddChar ((n:ZMod M) * (a-b)) =
      if a = b then (M:ℂ) else 0 := by
    rw [← sum_zmod_repr (fun n : ZMod M ↦ ZMod.stdAddChar (n * (a-b)))]
    simpa [sub_eq_zero] using AddChar.sum_mulShift (a-b) (ZMod.isPrimitive_stdAddChar M)
  have hiff : a = b ↔ d = e ∧ r = s := reduced_frequency_eq hd he hr hs
  simp only [hiff] at hsum
  rw [← hsum]
  apply sum_congr rfl
  intro n _
  rw [phase_as_character hd, phase_as_character he, mul_sub, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

/-- Orthogonality in any common period, before normalization. -/
theorem ramanujanProduct_orthogonality {d e M : ℕ} [NeZero M] (hd : d ∣ M) (he : e ∣ M) :
    ∑ n ∈ range M, ramanujanProduct d n * ramanujanProduct e n =
      if d = e then (M:ℝ) * d.totient else 0 := by
  apply Complex.ofReal_injective
  have hd' := (Nat.pos_of_dvd_of_pos hd (NeZero.pos M)).ne'
  have he' := (Nat.pos_of_dvd_of_pos he (NeZero.pos M)).ne'
  have hc (n : ℕ) : (ramanujanProduct e n : ℂ) =
      ∑ s ∈ (range e).filter (e.Coprime ·), conj (linearPhase ((s:ℝ)/e) n) := by
    rw [← map_sum, ← ramanujanProduct_eq_primitive_sum he', Complex.conj_ofReal]
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, ramanujanProduct_eq_primitive_sum hd', hc, sum_mul, mul_sum]
  rw [sum_comm]
  let R (x : ℕ) := (range x).filter (x.Coprime ·)
  trans ∑ r ∈ R d, ∑ s ∈ R e, if d = e ∧ r = s then (M:ℂ) else 0
  · apply sum_congr rfl
    intro r hr
    rw [sum_comm]
    exact sum_congr rfl fun s hs ↦ phase_pair_sum hd he hr hs
  · by_cases h : d = e
    · subst e
      have hsum (r : ℕ) (hr : r ∈ R d) :
          (∑ s ∈ R d, if d = d ∧ r = s then (M:ℂ) else 0) = M := by simp [hr]
      rw [sum_congr rfl hsum]
      simp [Nat.totient, R, mul_comm]
    · simp [h]

theorem ramanujanProduct_prime_pow {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    ramanujanProduct (p^k) n = primePowerRamanujan p n k := by
  by_cases hk : k = 0
  · simp [hk, ramanujanProduct, primePowerRamanujan]
  · simp [ramanujanProduct, Nat.primeFactors_prime_pow hk hp, hp.factorization_pow]

/-- Equation (17). -/
theorem primePowerRamanujan_orthogonality {p k l K : ℕ}
    (hp : p.Prime) (hk : k ≤ K) (hl : l ≤ K) :
    (∑ n ∈ range (p^K), primePowerRamanujan p n k * primePowerRamanujan p n l) /
      (p:ℝ)^K = if k = l then ((p^k).totient:ℝ) else 0 := by
  let : NeZero (p^K) := ⟨pow_ne_zero K hp.ne_zero⟩
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp_rw [← ramanujanProduct_prime_pow hp]
  rw [ramanujanProduct_orthogonality (pow_dvd_pow p hk) (pow_dvd_pow p hl)]
  simp only [(pow_right_strictMono₀ hp.one_lt).injective.eq_iff, Nat.cast_pow]
  split_ifs <;> field_simp
  simp

/-- The last shell includes zero and all multiples of p^K. -/
def valuationShell (p K n : ℕ) : Fin (K+1) :=
  ⟨Nat.findGreatest (fun i ↦ p^i ∣ n) K, Nat.lt_succ_of_le (Nat.findGreatest_le K)⟩

private theorem valuationShell_dvd {p K k : ℕ} (hp : p.Prime) (hk : k ≤ K) (n : ℕ) :
    p^k ∣ p^(valuationShell p K n).val ↔ p^k ∣ n := by
  rw [Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  refine ⟨fun h ↦ (pow_dvd_pow p h).trans ?_, Nat.le_findGreatest (P := fun i ↦ p^i ∣ n) hk⟩
  exact Nat.findGreatest_spec (P := fun i ↦ p^i ∣ n) (Nat.zero_le K) (by simp)

private theorem valuationShell_weight {p : ℕ} (hp : p.Prime) (K n : ℕ) :
    localWeight p (p^(valuationShell p K n).val) K = localWeight p n K := by
  suffices ∀ k ≤ K, localWeight p (p^(valuationShell p K n).val) k = localWeight p n k from
    this K le_rfl
  intro k
  induction k with
  | zero => simp [localWeight]
  | succ k ih =>
    intro hk
    have hk' : k ≤ K := by omega
    simp only [localWeight, valuationShell_dvd hp hk, valuationShell_dvd hp hk', ih hk']

/-- c_{p^i}, as a vector in the K+1 dimensional space of shell functions. -/
def ramanujanShellVector (p K : ℕ) (i j : Fin (K+1)) : ℝ :=
  primePowerRamanujan p (p^j.val) i.val

private theorem ramanujanShellVector_apply {p K : ℕ} (hp : p.Prime) (i : Fin (K+1)) (n : ℕ) :
    ramanujanShellVector p K i (valuationShell p K n) = primePowerRamanujan p n i.val := by
  obtain ⟨_|k, hk⟩ := i
  · simp [ramanujanShellVector, primePowerRamanujan]
  · simp only [ramanujanShellVector, primePowerRamanujan,
      valuationShell_dvd hp (by omega : k+1 ≤ K), valuationShell_dvd hp (by omega : k ≤ K)]

/-- Inner product with the ith Ramanujan vector. The coordinates are real. -/
def shellProjection (p K : ℕ) (i : Fin (K+1)) (F : ℕ → ℝ) : ℝ :=
  (∑ n ∈ range (p^K), primePowerRamanujan p n i.val * F n) / (p:ℝ)^K

private theorem shellProjection_sum {p K : ℕ} (hp : p.Prime) (i : Fin (K+1))
    (b : Fin (K+1) → ℝ) :
    shellProjection p K i (fun n ↦ ∑ j : Fin (K+1), b j * primePowerRamanujan p n j.val) =
      b i * (p^i.val).totient := by
  unfold shellProjection
  simp_rw [mul_sum, mul_left_comm (primePowerRamanujan p _ _) (b _) _]
  rw [sum_comm, sum_div]
  trans ∑ j : Fin (K+1), if i = j then b i * (p^i.val).totient else 0
  · apply sum_congr rfl
    intro j _
    rw [← mul_sum, mul_div_assoc, primePowerRamanujan_orthogonality hp
      (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)]
    by_cases h : i = j
    · simp [h]
    · simp [h, show i.val ≠ j.val from fun h' ↦ h (Fin.ext h')]
  · simp

/-- The character orthogonality (17) makes the K+1 shell vectors independent. -/
theorem ramanujanShellVector_independent {p : ℕ} (hp : p.Prime) (K : ℕ) :
    LinearIndependent ℝ (ramanujanShellVector p K) := by
  rw [Fintype.linearIndependent_iff]
  intro b hb i
  have hzero (n : ℕ) : (∑ j : Fin (K+1), b j * primePowerRamanujan p n j.val) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ramanujanShellVector_apply hp,
      Pi.zero_apply] using congrFun hb (valuationShell p K n)
  have h := shellProjection_sum hp i b
  have hφ : ((p^i.val).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos _)).ne'
  simp only [shellProjection, hzero, mul_zero, sum_const_zero, zero_div] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hφ

/-- The basis assertion preceding (18). -/
theorem ramanujanShellVector_span {p : ℕ} (hp : p.Prime) (K : ℕ) :
    Submodule.span ℝ (Set.range (ramanujanShellVector p K)) = ⊤ :=
  (ramanujanShellVector_independent hp K).span_eq_top_of_card_eq_finrank (by
    rw [Module.finrank_pi])

/-- Equation (18) with coefficients obtained by orthogonal projection. -/
theorem shell_expansion {p K : ℕ} (hp : p.Prime) (F : ℕ → ℝ)
    (hF : ∀ n, F (p^(valuationShell p K n).val) = F n) (n : ℕ) :
    F n = ∑ i : Fin (K+1),
      (shellProjection p K i F / (p^i.val).totient) * primePowerRamanujan p n i.val := by
  have hmem : (fun j : Fin (K+1) ↦ F (p^j.val)) ∈
      Submodule.span ℝ (Set.range (ramanujanShellVector p K)) := by
    rw [ramanujanShellVector_span hp]; exact Submodule.mem_top
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have he (t : ℕ) : F t = ∑ j : Fin (K+1), b j * primePowerRamanujan p t j.val := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ramanujanShellVector_apply hp, hF]
      using (congrFun hb (valuationShell p K t)).symm
  rw [he n]
  apply sum_congr rfl
  intro i _
  have hφ : ((p^i.val).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (pow_pos hp.pos _)).ne'
  rw [show F = _ from funext he, shellProjection_sum hp, mul_div_cancel_right₀ _ hφ]

/-- The density (8) has mean one. -/
theorem localWeight_sum {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ n ∈ range (p^K), (localWeight p n K : ℂ) = (p:ℂ)^K := by
  let : Fact p.Prime := ⟨hp⟩
  induction K with
  | zero => simp [localWeight]
  | succ k ih =>
    have hu (u : (ZMod (p^(k+1)))ˣ) :
        localWeight p (u : ZMod (p^(k+1))).val (k+1) = (p:ℝ) * (1-gamma p) / (p-1) := by
      have hn : ¬p ∣ (u : ZMod (p^(k+1))).val := by
        apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos k)).mp
        simp
      simpa using localWeight_of_exact_power (p := p) (j := 0) (Nat.zero_lt_succ k)
        (one_dvd (u : ZMod (p^(k+1))).val) (by simpa using hn)
    rw [sum_split_units_multiples]
    simp_rw [hu, localWeight_mul_prime hp, Complex.ofReal_mul, ← mul_sum, ih]
    rw [sum_const, card_univ, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ hp,
      nsmul_eq_mul]
    have hp1 : (p:ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
    push_cast [Nat.cast_sub hp.one_le]
    field_simp
    ring

/-- The probability of divisibility by p^k is γ^k. The multiple mean
normalizes by the size of the subgroup, giving the extra p^k factor. -/
theorem localWeight_multiple_mean {p k K : ℕ} (hp : p.Prime) (hk : k ≤ K) :
    multiplePhaseMean p K k (fun n ↦ (localWeight p n K : ℂ)) =
      ((p:ℂ) * (gamma p:ℂ))^k := by
  have hm (n : ℕ) : localWeight p (p^k*n) K =
      ((p:ℝ)*gamma p)^k * localWeight p n (K-k) := by
    induction k generalizing K with
    | zero => simp
    | succ k ih =>
      cases K with
      | zero => omega
      | succ K =>
        rw [pow_succ', mul_assoc, localWeight_mul_prime hp, ih (by omega), pow_succ',
          Nat.succ_sub_succ_eq_sub]
        ring
  have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [multiplePhaseMean, hm, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← mul_sum, localWeight_sum hp, mul_div_cancel_right₀ _ (pow_ne_zero _ hp0)]

/-- Evaluation of the numerator in (18) on every positive level. -/
theorem shellProjection_localWeight_succ {p K k : ℕ} (hp : p.Prime) (hk : k+1 ≤ K) :
    shellProjection p K ⟨k+1, Nat.lt_succ_of_le hk⟩ (fun n ↦ localWeight p n K) =
      ((p:ℝ) * gamma p)^(k+1) - ((p:ℝ) * gamma p)^k := by
  apply Complex.ofReal_injective
  simp only [shellProjection, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_natCast]
  rw [← localWeight_multiple_mean hp hk,
    ← localWeight_multiple_mean hp (by omega : k ≤ K)]
  exact localMixedMean_succ hp.pos hk _

/-- Equation (19), including b₁ = 1. -/
theorem shellProjection_localWeight {p K : ℕ} (hp : p.Prime) (i : Fin (K+1)) :
    shellProjection p K i (fun n ↦ localWeight p n K) / (p^i.val).totient =
      primePowerCoefficient p i.val := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  obtain ⟨_|k,hk⟩ := i
  · have he : (∑ n ∈ range (p^K), localWeight p n K) = (p:ℝ)^K := by
      apply Complex.ofReal_injective
      simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast] using
        localWeight_sum hp K
    simp [shellProjection, primePowerRamanujan, primePowerCoefficient, he, hp0]
  · rw [shellProjection_localWeight_succ hp (Nat.le_of_lt_succ hk)]
    rw [show (⟨k+1,hk⟩ : Fin (K+1)).val = k+1 from rfl, Nat.totient_prime_pow_succ hp]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
      Nat.cast_one, primePowerCoefficient, mul_pow, pow_succ]
    field_simp

/-- Equation (18), with the explicit coefficients (19), at every integer residue. -/
theorem localWeight_eq_ramanujan_sum {p : ℕ} (hp : p.Prime) (n K : ℕ) :
    localWeight p n K =
      ∑ k ∈ range (K+1), primePowerCoefficient p k * primePowerRamanujan p n k := by
  have h := shell_expansion hp (fun t ↦ localWeight p t K) (valuationShell_weight hp K) n
  simp_rw [shellProjection_localWeight hp] at h
  exact h.trans (Fin.sum_univ_eq_sum_range (fun k ↦
    primePowerCoefficient p k * primePowerRamanujan p n k) (K+1))

end
end LottTheorems.Cubes
