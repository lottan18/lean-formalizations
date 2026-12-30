import GroupIntersective.Background

/-! The κ=1 classes in (12.2), and extraction of one cube-full part
via (12.3). -/
noncomputable section
open Real Finset
namespace GroupIntersective.Sparse

variable {A : Finset ℤ} {P : Finset (ℕ × ℕ)} {ε D B ξ M : ℝ}

def weighted (ε : ℝ) (A : Finset ℤ) (ξ : ℝ) (P : Finset (ℕ × ℕ)) :=
  ∑ p ∈ P, qDecay 2 (ε/6) p.1 * ‖indicatorHat A (point p + ξ)‖^2

def low (D B : ℝ) := (fractions D).filter (fun p => kappa p.1 B = 1)
def high (D B : ℝ) := (fractions D).filter (fun p => ¬ kappa p.1 B = 1)

def cubeParts (P : Finset (ℕ × ℕ)) := P.image (fun p => star p.1)
def part (P : Finset (ℕ × ℕ)) (t : ℕ) := P.filter (fun p => star p.1 = t)

theorem sum_weighted (ε B D : ℝ) (A : Finset ℤ) (ξ : ℝ) :
    weighted ε A ξ (low D B) + weighted ε A ξ (high D B) = frequencyMass (ε/6) D A ξ :=
  sum_filter_add_sum_filter_not (fractions D) _ _

theorem cube_mem {t : ℕ} (h : t ∈ cubeParts P) : CubeFull t := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  exact star_full p.1

theorem part_mem {t : ℕ} (h : t ∈ cubeParts P) : (part P t).Nonempty := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  exact ⟨_,mem_filter.mpr ⟨hp,rfl⟩⟩

theorem part_low {p : ℕ × ℕ} {t : ℕ} (hp : p ∈ part (low D B) t) : InClass D B t 0 p := by
  obtain ⟨hp,hs⟩ := mem_filter.mp hp
  obtain ⟨hp,hk⟩ := mem_filter.mp hp
  exact ⟨hp,hs,by rw [hk]⟩

theorem star_le {p : ℕ × ℕ} (hp : p ∈ fractions D) : star p.1 ≤ p.1 := by
  obtain ⟨q,a⟩ := p
  obtain ⟨hq,_⟩ := mem_fractions.mp hp
  change star q ≤ q
  exact Nat.le_of_dvd (by omega) ⟨_,(split (show 0 < q by omega)).symm⟩

theorem parts_bound (he : 0 < ε) (hp : P ⊆ fractions D) (A : Finset ℤ) (ξ : ℝ) :
    weighted ε A ξ P ≤ ∑ t ∈ cubeParts P, qDecay 2 (ε/6) t * energy A ξ (part P t) := by
  unfold weighted
  rw [← sum_fiberwise_of_maps_to (s:=P) (t:=cubeParts P)
    (g:=fun p => star p.1) (fun p hp' => mem_image_of_mem _ hp')]
  apply sum_le_sum
  intro t _
  rw [energy,mul_sum]
  apply sum_le_sum
  intro p hp'
  obtain ⟨hm,rfl⟩ := mem_filter.mp hp'
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (star_full p.1).1))
    (Nat.cast_le.mpr (star_le (hp hm))) (div_nonpos_of_nonpos_of_nonneg (by norm_num)
      (by positivity))

theorem extract_cube (he : 0 < ε) (he' : ε < 6) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (D B : ℝ) (A : Finset ℤ) (ξ M : ℝ), 0 ≤ M →
      K*M < weighted ε A ξ (low D B) →
      ∃ t ∈ cubeParts (low D B), M < energy A ξ (part (low D B) t) := by
  let σ := 1/(2+ε/6)
  have hσ : 1 < σ*3 := by
    unfold σ
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨K,hK⟩ := cube_uniform hσ
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro D B A ξ M hM hm
  by_contra! hno
  apply hm.not_ge
  apply (parts_bound he (filter_subset _ _ : low D B ⊆ fractions D) A ξ).trans
  apply le_trans (b:=∑ t ∈ cubeParts (low D B), qDecay 2 (ε/6) t * M)
  · exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hno t ht)
      (by unfold qDecay; positivity)
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ hM
  apply le_trans _ (le_max_right _ _)
  simpa only [qDecay,Nat.cast_ofNat,σ,neg_div] using
    hK (cubeParts (low D B)) (fun _ ht => cube_mem ht)

end GroupIntersective.Sparse
