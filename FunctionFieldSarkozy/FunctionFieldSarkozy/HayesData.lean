import FunctionFieldSarkozy.EulerProduct

/-! Above the conductor degree, the residue class and the leading digits
of a monic polynomial vary independently and uniformly. -/
namespace FunctionFieldSarkozy.Paper.Hayes
open Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {ℓ n : ℕ} {r : K[X]}

abbrev Data (r : K[X]) (ℓ : ℕ) := AdjoinRoot r × (Fin ℓ → K)

def project (r : K[X]) (ℓ n : ℕ) (f : K[X]) : Data r ℓ :=
  (AdjoinRoot.mk r f,digits ℓ n f)

omit [Fintype K] in
theorem project_add (r : K[X]) (ℓ n : ℕ) (f g : K[X]) :
    project r ℓ n (f+g) = project r ℓ n f + project r ℓ n g := by
  ext <;> simp [project,digits]

omit [Fintype K] in
theorem project_onto (hr : r.Monic) (hn : 0 < n) (hd : ℓ+r.natDegree ≤ n) (y : Data r ℓ) :
    ∃ g : K[X], g.natDegree < n ∧ project r ℓ n g = y := by
  let a := cut n y.2
  obtain ⟨b,hb⟩ := AdjoinRoot.mk_surjective (y.1-AdjoinRoot.mk r a)
  let c := b %ₘ r
  have he : AdjoinRoot.mk r c = y.1-AdjoinRoot.mk r a := by
    unfold c
    rw [← AdjoinRoot.modByMonicHom_mk hr,AdjoinRoot.mk_leftInverse hr,hb]
  have hc (k) (hk : r.natDegree ≤ k) : c.coeff k = 0 :=
    coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt b hr).trans_le
      (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hk)))
  refine ⟨a+c,?_,?_⟩
  · apply lt_of_not_ge
    intro h
    have hne : a+c ≠ 0 := fun he => by rw [he,natDegree_zero] at h; omega
    apply leadingCoeff_ne_zero.mpr hne
    rw [leadingCoeff,coeff_add,cut_high hn y.2 h,hc _ (by omega),add_zero]
  · apply Prod.ext
    · change AdjoinRoot.mk r (a+c) = y.1
      rw [map_add,he,add_sub_cancel]
    · funext i
      change (a+c).coeff (n-(i.val+1)) = y.2 i
      rw [coeff_add,cut_low (by omega) y.2 i,hc _ (by omega),add_zero]

theorem level_shift (g : K[X]) (hg : g.natDegree < n) {f : K[X]}
    (hf : f ∈ level K n n) : f+g ∈ level K n n := by
  obtain ⟨hf,hd⟩ := mem_filter.mp hf
  have hh := (mem_filter.mp hf).2
  have hm : IsMonicOfDegree (f+g) n := by
    rw [isMonicOfDegree_iff]
    exact ⟨(natDegree_add_le _ _).trans (max_le hd.le hg.le),by
      rw [coeff_add,coeff_eq_zero_of_natDegree_lt hg,add_zero,← hd,hh.coeff_natDegree]⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_box.mpr hm.natDegree_eq.le,hm.monic⟩,hm.natDegree_eq⟩

theorem project_sum [Fintype (AdjoinRoot r)] (hr : r.Monic) (hn : 0 < n)
    (hd : ℓ+r.natDegree ≤ n) (F : Data r ℓ → ℂ) (hz : ∑ y, F y = 0) :
    ∑ f ∈ level K n n, F (project r ℓ n f) = 0 := by
  let T := level K n n
  have ht (y) : ∑ f ∈ T, F (project r ℓ n f + y) = ∑ f ∈ T, F (project r ℓ n f) := by
    obtain ⟨g,hg,rfl⟩ := project_onto hr hn hd y
    refine sum_bij (fun f _ => f + g) (fun _ h => level_shift g hg h)
      (fun _ _ _ _ h => add_right_cancel h) ?_ ?_
    · intro f hf
      refine ⟨f+ -g,level_shift _ (by simpa using hg) hf,by abel⟩
    · exact fun _ _ => by rw [project_add]
  have he : ∑ y, ∑ f ∈ T, F (project r ℓ n f + y) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun f _ => (Equiv.sum_comp (Equiv.addLeft (project r ℓ n f)) F).trans hz
  simp only [ht,sum_const,card_univ,nsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end
end FunctionFieldSarkozy.Paper.Hayes
