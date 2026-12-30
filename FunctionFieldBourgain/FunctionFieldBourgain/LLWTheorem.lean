import FunctionFieldBourgain.LLWScale

/-! # Lê–Liu–Wooley Theorem 3.1, Appendix B
The three auxiliary arithmetic estimates are separated so their precise
scope, constants and uniformity can be checked independently. -/
noncomputable section
namespace FunctionFieldBourgain.LLWProof
open Polynomial Finset Filter
open scoped Classical
variable {F : Type*} {ι : Type} [Field F] [Fintype F] [Fintype ι] {p : ℕ}
  [Fact p.Prime] [CharP F p] {r : ι → ℕ} {i : ι} {s t n M k : ℕ}

theorem accuracy_of_close {α : Torus F} {g : F[X]} {L : ℝ}
    (h : Close (k*n-M) (multiplyFreq α g)) (hM : (M:ℝ) ≤ L) :
    Accuracy k n L α g := by
  intro f _ hf
  have he : f.natDegree + 1 + M ≤ k*n := by
    exact_mod_cast (show (f.natDegree:ℝ) + 1 + M ≤ (k:ℝ)*n by linarith)
  exact h f (mem_ball.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (show f.natDegree < k*n-M by omega))))

theorem approximate_moment (P : PrimeCount F) (K : KGPartition F p)
    (hr' : Function.Injective r) (hr : ∀ j, 0 < r j) (hi : StarMax p r i)
    (hs : 0 < s) {ε δ B : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hsmall : 2*r i*δ ≤ 1/8) (heps : 2*r i*δ ≤ ε/2)
    (hB : 0 < B) (hmean : ∀ t : ℕ, 0 < t →
        J F p r s t ≤ B * (Fintype.card F : ℝ)^(((2*s:ℕ) - (weight p r:ℝ) + δ)*t)) :
    ∀ᶠ n : ℕ in atTop, ∀ (α : ι → Torus F) (η : ℝ), 0 ≤ η → η ≤ 1/(8*s)*n →
      threshold F η ≤ ‖weyl r n α‖ₑ →
        ∃ g : F[X], Reduced g (roundFrac (α i) g) ∧ (g.natDegree:ℝ) ≤ ε*n+(2*s:ℕ)*η ∧
          Accuracy (r i) n (ε*n+(2*s:ℕ)*η) (α i) g := by
  have hq : 1 < (Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=F)
  obtain ⟨A,hA,hpart⟩ := K (r i) hi.1 δ hδ
  obtain ⟨D,hD⟩ := eventually_atTop.mp (P (r i) (hr i))
  filter_upwards [parameter_scale hδ (hr i) hs hε hsmall heps D,
    absorb_factor hq hA hB (mul_pos (Nat.cast_pos.mpr (hr i)) hδ)] with n hscale hf
  intro α η hη hη' hh
  obtain ⟨M,hM,hMD,hn,hlo,hup⟩ := hscale η hη hη'
  obtain ⟨g,hg,hd,ha⟩ := dirichlet (α i) (r i*M)
  have hok : g.natDegree ≤ M ∧ Close (r i*n-M) (multiplyFreq (α i) g) := by
    by_contra hbad
    obtain ⟨m,c,hm,hcol,hkg⟩ := hpart g hg.1 (primePool M g)
      (fun _ h => (mem_filter.mp h).2.2.2.2)
    have hb := moment_bounds hr' hr hi hh hg hd ha hbad hM hn (hD M hMD g hg.1 hd) hcol hkg s
    have ht := cancel_moment hq hA hδ hM hd hm (J_nonneg _ _ _ _ _)
      (hmean (n-M) (by omega)) hb
    exact incompatible hq hA hB hδ (hr i) (by omega : M ≤ n) rfl hf ht hlo
  exact ⟨g,hg,(Nat.cast_le.mpr hok.1).trans hup,accuracy_of_close hok.2 hup⟩

theorem approximate (P : PrimeCount F) (K : KGPartition F p) (V : MeanValue F p)
    (hr' : Function.Injective r) (hr : ∀ j, 0 < r j) (hi : StarMax p r i)
    (hs : 0 < s) (ho : order p r ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (α : ι → Torus F) (η : ℝ), 0 ≤ η → η ≤ 1/(8*s)*n →
      threshold F η ≤ ‖weyl r n α‖ₑ →
        ∃ g : F[X], Reduced g (roundFrac (α i) g) ∧ (g.natDegree:ℝ) ≤ ε*n+(2*s:ℕ)*η ∧
          Accuracy (r i) n (ε*n+(2*s:ℕ)*η) (α i) g := by
  obtain ⟨δ,hδ,hsmall,heps⟩ := parameter_choice (hr i) hε
  obtain ⟨B,hB,hmean⟩ := V ι r hr' hr s hs ho δ hδ
  exact approximate_moment P K hr' hr hi hs hε hδ hsmall heps hB hmean

/-- Theorem 3.1 from the prime polynomial count, the partition estimate
and the mean value theorem. Constants are c=1/(8s) and C=2s. -/
theorem llw_of_inputs (P : PrimeCount F) (K : KGPartition F p) (V : MeanValue F p) :
    LLW F p := by
  intro κ _ r hr' hr
  let s := max 1 (order p r)
  have hs : 0 < s := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  refine ⟨1/(8*s),((2*s:ℕ):ℝ),by positivity,by positivity,?_⟩
  intro ε hε
  have ht : ∀ᶠ n : ℕ in atTop, ∀ i, StarMax p r i →
      ∀ (α : κ → Torus F) (η : ℝ), 0 ≤ η → η ≤ 1/(8*s)*n →
      threshold F η ≤ ‖weyl r n α‖ₑ →
        ∃ g : F[X], Reduced g (roundFrac (α i) g) ∧ (g.natDegree:ℝ) ≤ ε*n+(2*s:ℕ)*η ∧
          Accuracy (r i) n (ε*n+(2*s:ℕ)*η) (α i) g := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun hi => ?_))
    exact approximate P K V hr' hr hi hs (le_max_right _ _) hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  exact ⟨N,fun n hn α η hη hη' hh i hi => hN n hn i hi α η hη hη' hh⟩

end FunctionFieldBourgain.LLWProof
