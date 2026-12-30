import GroupIntersective.LocalContent

/-! Lemma 6.2. The positive-degree content of every auxiliary
polynomial divides one fixed nonzero integer. -/
noncomputable section
open Polynomial Finset PadicInt
namespace GroupIntersective

variable {h : ℤ[X]} (hi : IsIntersective h)

theorem uniform_content_divisor :
    ∃ D : ℕ, 0 < D ∧ ∀ ℓ : ℕ, 0 < ℓ → linearContent (auxiliary hi ℓ) h.natDegree ∣ D := by
  have hn : h ≠ 0 := by
    obtain ⟨x,hx,_⟩ := hi 1 one_pos
    intro he
    simp [he] at hx
  choose b hb hdiv using fun i => fixed_nonzero_divisor hn (hasseDeriv i h)
  refine ⟨∏ i ∈ Icc 1 h.natDegree, (b i).natAbs, prod_pos fun i _ => Int.natAbs_pos.mpr (hb i), ?_⟩
  intro ℓ hℓ
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  let : Fact p.Prime := ⟨hp⟩
  let m := multiplicity hi p
  have hm : m ∈ Icc 1 h.natDegree := mem_Icc.mpr ⟨multiplicity_pos hi hp,multiplicity_le hi p⟩
  apply dvd_trans _ (dvd_prod_of_mem (fun i => (b i).natAbs) hm)
  let φ := (aeval (rootAt h hi p) : ℤ[X] →ₐ[ℤ] ℤ_[p]).toRingHom
  have hd : (linearContent (auxiliary hi ℓ) h.natDegree:ℤ_[p]) ∣ (b m : ℤ_[p]) :=
    (local_content hi p hℓ).trans (hdiv m ℤ_[p] φ (rootAt_eval h hi p) (multiplicity_nonzero hi p))
  have hd' : (p:ℤ_[p])^e ∣ (b m:ℤ_[p]) := by
    rw [← Nat.cast_pow]
    exact (_root_.map_dvd (Nat.castRingHom ℤ_[p]) hpe).trans hd
  have he := Int.natAbs_dvd_natAbs.mpr ((PadicInt.pow_p_dvd_int_iff _ _).mp hd')
  simpa using he

theorem lemma_6_2 :
    ∃ D : ℕ, 0 < D ∧ ∀ ℓ : ℕ, 0 < ℓ → linearContent (auxiliary hi ℓ) h.natDegree ≤ D := by
  obtain ⟨D,hD,hd⟩ := uniform_content_divisor hi
  exact ⟨D,hD,fun ℓ hℓ => Nat.le_of_dvd hD (hd ℓ hℓ)⟩

end GroupIntersective
