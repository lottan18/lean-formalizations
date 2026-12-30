import FunctionFieldBourgain.ECHeads

/-! The congruence attached to a pair of regular heads. The remaining
variables are all in one residue class modulo w. Translate by its negative
and use Frobenius to retain just the independent coordinates. -/
noncomputable section
namespace FunctionFieldBourgain.EC
open Polynomial Finset LLWProof Filter
open scoped Classical
variable {F ι I : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype I] {p k n m s : ℕ}
    [Fact p.Prime] [CharP F p] {r : ι → ℕ} {w z : F[X]}

def sums (p : ℕ) (r : ι → ℕ) (x : I → F[X]) (i : ↥(shadow p r)) := ∑ j, x j ^ i.val

omit [Fintype F] in
lemma sums_translate {x y : I → F[X]} (h : sums p r x = sums p r y) (c : F[X]) :
    sums p r (fun i => x i + c) = sums p r (fun i => y i + c) := by
  funext j
  have ht (v : I → F[X]) :
      sums p r (fun i => v i + c) j =
        ∑ l ∈ range (j.val+1), (∑ i, v i ^ l) * c^(j.val-l) * (j.val.choose l:F[X]) := by
    simpa [signedSum,sums] using signed_translate (fun _ => 1) v c j.val
  rw [ht,ht]
  apply sum_congr rfl
  intro l _
  by_cases hz : l=0
  · simp [hz]
  by_cases hb : Below p l j.val
  · obtain ⟨_,i,hi⟩ := mem_shadow.mp j.property
    have he : (∑ a, x a ^ l) = ∑ a, y a ^ l :=
      congrFun h ⟨l,mem_shadow.mpr ⟨Nat.pos_of_ne_zero hz,i,hb.trans hi⟩⟩
    rw [he]
  · rw [(CharP.cast_eq_zero_iff F[X] p _).mpr (not_not.mp hb),mul_zero,mul_zero]

omit [Fintype F] in
lemma sums_strip {x y : I → F[X]} (h : sums p r x = sums p r y) (i : Keys p r) :
    (∑ j, x j ^ i.val) = ∑ j, y j ^ i.val := by
  obtain ⟨a,ha,he⟩ := mem_image.mp i.property
  have ht (u : I → F[X]) :
      sums p r u ⟨a,ha⟩ = iterateFrobenius F[X] p (a.factorization p) (∑ j, u j ^ i.val) := by
    rw [map_sum,sums]
    apply sum_congr rfl
    intro j _
    rw [iterateFrobenius_def,← pow_mul,mul_comm i.val,← he,strip,
      Nat.ordProj_mul_ordCompl_eq_self]
  apply iterateFrobenius_inj F[X] p (a.factorization p)
  rw [← ht,← ht,h]

def progress (w z : F[X]) (v : Fin s → F[X]) := fun j => w*v j + z

def profile (p : ℕ) (r : ι → ℕ) (w z : F[X]) (x : I → F[X]) (v : Fin s → F[X]) :=
  sums p r x + sums p r (progress w z v)

omit [Fintype F] [Fact p.Prime] [CharP F p] in
lemma joint (w z : F[X]) (x : I → F[X]) (u : Fin s → F[X]) :
    profile p r w z x u = sums p r (Sum.elim x (progress w z u)) := by
  funext j
  simp [profile,sums,Fintype.sum_sum_type]

omit [Fintype F] in
lemma profile_dvd {x y : I → F[X]} {u v : Fin s → F[X]}
    (h : profile p r w z x u = profile p r w z y v) (i : Keys p r) :
    w ^ i.val ∣ (∑ j, (x j + -z)^i.val) - (∑ j, (y j + -z)^i.val) := by
  rw [joint,joint] at h
  have he := sums_strip (sums_translate h (-z)) i
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,progress,
    add_neg_cancel_right,mul_pow,← mul_sum] at he
  refine ⟨(∑ j, v j ^ i.val) - (∑ j, u j ^ i.val),?_⟩
  rw [mul_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))

lemma profile_tail (p : ℕ) [Fact p.Prime] [CharP F p] (r : ι → ℕ) (hw : w ≠ 0)
    (z : F[X]) (x y : I → F[X]) (s t : ℕ) :
    (∑ u ∈ tuples F s t, ∑ v ∈ tuples F s t,
      if profile p r w z x u = profile p r w z y v then (1:ℝ) else 0) ≤ J F p r s t := by
  let f := fun u : Fin s → F[X] => sums p r (progress w z u)
  have hh := pair_le (tuples F s t) f ((sums p r y - sums p r x) + ·)
    (add_right_injective _)
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    have he : profile p r w z x u = profile p r w z y v ↔
        sums p r y - sums p r x + f v = f u := by
      change sums p r x + f u = sums p r y + f v ↔ _
      rw [sub_add_eq_add_sub,sub_eq_iff_eq_add']
      exact eq_comm
    simp only [he]
  · apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    have he : f v = f u ↔ Matches p r v u := by
      rw [← affine_iff v u hw z]
      exact ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext fun i => h _ i.2⟩
    unfold Matches at he
    simp only [he]

/-- Once the first regular tuple is fixed, conditioning bounds the number
of possible second tuples. Each pair leaves at most one unshifted mean
value for the remaining variables. -/
theorem profile_bound (hw : Irreducible w) (hk : 0 < height p r)
    (hn : n ≤ height p r*w.natDegree) (z : F[X]) (s t : ℕ) :
    (∑ x ∈ regular p r n w, ∑ y ∈ regular p r n w,
      ∑ u ∈ tuples F s t, ∑ v ∈ tuples F s t,
      if profile p r w z x u = profile p r w z y v then (1:ℝ) else 0) ≤
      (Fintype.card F:ℝ)^(rankSize p r*n) *
        (((∏ i : Keys p r, i.val : ℕ) : ℝ) * ((Fintype.card F:ℝ)^w.natDegree)^
          (rankSize p r * height p r - weight p r) * J F p r s t) := by
  let C := ((∏ i : Keys p r, i.val : ℕ) : ℝ) * ((Fintype.card F:ℝ)^w.natDegree)^
          (rankSize p r * height p r - weight p r)
  have hj := J_nonneg F p r s t
  apply le_trans (sum_le_sum (g:=fun _ => C * J F p r s t) (fun x _ => ?_))
  · rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold C; positivity)
    rw [← Nat.cast_pow,← heads_card]
    exact Nat.cast_le.mpr (filter_subset _ _ |> card_le_card)
  let b := fun i : Keys p r => ∑ j, (x j + -z)^i.val
  let S := conditioned p r n w z b
  have hc : (S.card:ℝ) ≤ C := by unfold S C; exact_mod_cast conditioned_bound (z:=z) hw hk hn b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hj)
  rw [← nsmul_eq_mul,← sum_const]
  have hsub : S ⊆ regular p r n w := filter_subset _ _
  refine le_trans (le_of_eq (sum_subset hsub ?_).symm) ?_
  · intro y hy hys
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro v _
    exact if_neg (fun he => hys (conditioned_mem.mpr ⟨hy,profile_dvd he.symm⟩))
  · exact sum_le_sum (fun y _ => profile_tail p r hw.ne_zero z x y s t)
end FunctionFieldBourgain.EC
