import Early.SumRealModel
import Early.SumFreiman

/-! # Positive real sets with a small product set

Corollary 2.2 of arXiv:2307.06874. The proof uses an integral model
of the logarithms. The extra coordinate and the planar sumset bound
show that in the 3k−4 range the logarithms already lie on a rational
line. Clearing denominators then preserves the containing progression,
including terms absent from the given set.

In the 3k−3 range the planar equality case gives the union of two
progressions. We retain the integer exponent set and its sumset size
in the other case. -/

open Finset
open scoped Pointwise
noncomputable section
namespace Early.SumProduct
variable {A : Finset ℝ}

theorem geometric_model_small (hp : ∀ a ∈ A, 0 < a) (hk : 3 ≤ A.card)
    (h : (A*A).card ≤ 3*A.card-4) : GeometricModel A := by
  obtain ⟨m,B,hm,hp',hk',hc,he⟩ := RealLogs.normalize hp (by omega)
  rcases RealLogs.model_or_projection hm hp' he (card_pos.mp (by omega)) with ht|⟨v,ha,hd⟩
  · exact ht
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show
    (B.image (fun b => v b / b)).card ≠ 0 by omega)
  obtain ⟨R⟩ := Fan.make hp' ha hn
  have := R.lower (by omega)
  omega

theorem GeometricModel.short (hm : GeometricModel A) (hk : 3 ≤ A.card)
    (h : (A*A).card ≤ 3*A.card-4) {l : ℕ} (hl : (A*A).card + 1 ≤ A.card + l) :
    ∃ x r : ℝ, 0 < x ∧ 1 < r ∧ A ⊆ geometric x r l := by
  obtain ⟨x,r,S,hx,hr,hs,hc,hc',he⟩ := hm
  obtain ⟨a,d,M,C,_,hd,_,hb,_,hf,hM⟩ := Freiman.progression hs (by omega) (by omega)
  have hpos : 0 < r := zero_lt_one.trans hr
  refine ⟨x*r^a,r^d,mul_pos hx (pow_pos hpos _),one_lt_pow₀ hr hd.ne',?_⟩
  intro z hz
  rw [he,hf] at hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hi
  have := hb b hb'
  exact mem_image.mpr ⟨b,mem_range.mpr (by omega),by rw [pow_add,mul_comm b d,pow_mul,mul_assoc]⟩

/-- Corollary 2.2, with exactly k+b terms in the containing progression. -/
theorem corollary_2_2 {b : ℕ} (hp : ∀ a ∈ A, 0 < a)
    (he : (A*A).card = 2*A.card-1+b) (h : (A*A).card ≤ 3*A.card-4) :
    ∃ x r : ℝ, 0 < x ∧ 1 < r ∧ A ⊆ geometric x r (A.card+b) := by
  by_cases hn : A.Nonempty
  · have hc := card_pos.mpr hn
    have hk : 3 ≤ A.card := by omega
    exact (geometric_model_small hp hk h).short hk h (by omega)
  · rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨1,2,one_pos,one_lt_two,empty_subset _⟩

theorem geometric_model_three (hp : ∀ a ∈ A, 0 < a) (hk : 7 ≤ A.card)
    (h : (A*A).card ≤ 3*A.card-3) : GeometricModel A ∨ TwoRealGP A := by
  obtain ⟨m,B,hm,hp',hk',hc,he⟩ := RealLogs.normalize hp (by omega)
  rcases RealLogs.model_or_projection hm hp' he (card_pos.mp (by omega)) with ht|⟨v,ha,hd⟩
  · exact Or.inl ht
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show
    (B.image (fun b => v b / b)).card ≠ 0 by omega)
  obtain ⟨R⟩ := Fan.make hp' ha hn
  exact Or.inr (RealLogs.two_of_AP hm he
    (R.two (by omega) (by unfold Fan.Rows.tight; omega) (by omega)))

/-- The alternatives of Corollary 3.2 without the first length restriction. -/
theorem corollary_3_2_containment (hp : ∀ a ∈ A, 0 < a) (hk : 7 ≤ A.card)
    (h : (A*A).card ≤ 3*A.card-3) :
    (∃ (x r : ℝ) (l : ℕ), 0 < x ∧ 1 < r ∧ A ⊆ geometric x r l) ∨ TwoRealGP A := by
  rcases geometric_model_three hp hk h with ⟨x,r,S,hx,hr,_,_,_,he⟩|ht
  · obtain ⟨l,hl⟩ := exists_nat_subset_range S
    refine Or.inl ⟨x,r,l,hx,hr,?_⟩
    rw [he]
    exact image_mono _ hl
  · exact Or.inr ht

end Early.SumProduct
end
