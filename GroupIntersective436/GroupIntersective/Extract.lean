import GroupIntersective.LowParts

/-! Extracting the modulus and progression at the end of §12. -/
noncomputable section
open Real Finset Polynomial
namespace GroupIntersective.Sparse

variable {ε b : ℝ}

theorem extract_low (he : 0 < ε) (he' : ε < 6) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
    ∀ (D B ξ X : ℝ) (A : Finset ℤ), 0 < X → 0 < density A X →
      b*(density A X)^2*X^2 ≤ frequencyMass (ε/6) D A ξ →
      weighted ε A ξ (high D B) ≤ b/2*(density A X)^2*X^2 →
      ∃ (t : ℕ), 0 < t ∧ (t:ℝ) ≤ D ∧
        let Q := firstModulus t B
        4*η*(density A X)^2*X^2 ≤ ∑ a ∈ (range Q).erase 0, ‖indicatorHat A (a/(Q:ℝ)+ξ)‖^2 := by
  obtain ⟨K,hK,h⟩ := extract_cube he he'
  have hK0 : 0 < K := by linarith
  let η := min (1/2) (b/(16*K))
  have hη : 0 < η := by unfold η; positivity
  have hη' : K*(4*η) < b/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 16*K)).mp (min_le_right (1/2) (b/(16*K)))
    unfold η; linarith
  refine ⟨η,hη,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  intro D B ξ X A hx ha hm ht
  have hsmall : K*(4*η*(density A X)^2*X^2) < weighted ε A ξ (low D B) := by
    have hs := mul_lt_mul_of_pos_right hη' (by positivity : 0 < (density A X)^2*X^2)
    linarith [sum_weighted ε B D A ξ]
  obtain ⟨t,ht,hbig⟩ := h D B A ξ _ (by positivity) hsmall
  have hne := (cube_mem ht).1
  obtain ⟨⟨q,a⟩,hp⟩ := part_mem ht
  obtain ⟨hfrac,hstar,_⟩ := part_low hp
  have hle : (t:ℝ) ≤ D := by
    rw [← hstar]
    exact (Nat.cast_le.mpr (star_le hfrac)).trans (mem_fractions.mp hfrac).2.1
  exact ⟨t,Nat.pos_of_ne_zero hne,hle,hbig.le.trans
    (equation_12_10 A ξ hne (D:=D) (B:=B) (fun _ hp' => part_low hp'))⟩

theorem low_progression {h : ℤ[X]} (hi : IsIntersective h)
    (he : 0 < ε) (he' : ε < 6) (hb : 0 < b) :
    ∃ η c : ℝ, 0 < η ∧ η < 1 ∧ 0 < c ∧
    ∀ (D B ξ X : ℝ) (A : Finset ℤ), 1 ≤ X → A ⊆ box X → 0 < density A X →
      b*(density A X)^2*X^2 ≤ frequencyMass (ε/6) D A ξ →
      weighted ε A ξ (high D B) ≤ b/2*(density A X)^2*X^2 →
      (∀ t : ℕ, 0 < t → (t:ℝ) ≤ D → let Q := firstModulus t B
        |ξ| ≤ 1/(2*(Q:ℝ)) ∧ (Q:ℝ)^3 ≤ η*X^2 ∧ 3*(Q:ℝ) ≤ X) →
      ∃ (t : ℕ), 0 < t ∧ (t:ℝ) ≤ D ∧
        let Q := firstModulus t B
        ∃ (x : ℤ) (n : ℕ), 0 < n ∧ Progression X x (scale hi Q) n ∧
          c * η * X / ((scale hi Q:ℝ) * max 1 (|ξ| * X)) ≤ n ∧
          (1+η/20)*(density A X) ≤ density (pullback A x (scale hi Q) n) n := by
  obtain ⟨η,hη,hη',h⟩ := extract_low he he' hb
  obtain ⟨c,hc,hp⟩ := lemma_5_4
  refine ⟨η,c,hη,hη',hc,?_⟩
  intro D B ξ X A hx hA ha hm ht hsize
  have hx0 : 0 < X := by linarith
  obtain ⟨t,ht,hle,hbig⟩ := h D B ξ X A hx0 ha hm ht
  obtain ⟨hξ,hs,hq⟩ := hsize t ht hle
  exact ⟨t,ht,hle,hp _ hi X A η (firstModulus t B) ξ hx hA hη hη' (first_pos ht.ne' _)
    (Or.inr ⟨hq,final_mass hx0 hA hξ hs hbig⟩)⟩

end GroupIntersective.Sparse
