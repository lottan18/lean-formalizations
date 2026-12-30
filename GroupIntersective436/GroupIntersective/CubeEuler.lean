import GroupIntersective.Progression

/-! Equation (12.3). Finite Euler products, then the uniform bound
obtained from the convergent series of third powers. -/
noncomputable section
open Real Finset
open scoped Classical
namespace GroupIntersective

def CubeFull (n : ℕ) := n ≠ 0 ∧ ∀ p ∈ n.primeFactors, 3 ≤ n.factorization p

def cubePowers (K : ℕ) := insert 0 (Ico 3 (K+3))

theorem factorization_product {P : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hp : n.primeFactors ⊆ P) :
    ∏ p ∈ P, p^n.factorization p = n := by
  apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization hn).symm
  symm
  apply prod_subset hp
  intro p _ h
  have hz : n.factorization p = 0 := by
    by_contra hh
    apply h
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hh
  rw [hz,pow_zero]

theorem cube_euler (σ : ℝ) {P A : Finset ℕ} {K : ℕ}
    (hA : ∀ n ∈ A, CubeFull n ∧ n.primeFactors ⊆ P ∧ n ≤ K) :
    ∑ n ∈ A, (n:ℝ)^(-σ) ≤ ∏ p ∈ P, ∑ k ∈ cubePowers K, ((p:ℝ)^(-σ))^k := by
  let f := fun n : ℕ => fun p : P => n.factorization p.val
  let g := fun z : P → ℕ => ∏ p : P, ((p.val:ℝ)^(-σ))^(z p)
  have hv (n : ℕ) (hn : n ∈ A) : ∏ p : P, p.val^(f n p) = n := by
    exact (prod_attach P (fun p => p^n.factorization p)).trans
      (factorization_product (hA n hn).1.1 (hA n hn).2.1)
  have he (n : ℕ) (hn : n ∈ A) : g (f n) = (n:ℝ)^(-σ) := by
    have hh := congrArg (powerHom (-σ)) (hv n hn)
    simpa only [g,map_prod,map_pow,powerHom_apply] using hh
  have hi : Set.InjOn f (A : Set ℕ) := by
    intro a ha b hb h
    rw [← hv a ha,h,hv b hb]
  have hs : A.image f ⊆ Fintype.piFinset (fun _ : P => cubePowers K) := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨hfull,_,hK⟩ := hA n hn
    apply Fintype.mem_piFinset.mpr
    intro p
    rw [cubePowers,mem_insert,mem_Ico]
    by_cases h : n.factorization p.val = 0
    · exact Or.inl h
    · have hp : p.val ∈ n.primeFactors := by
        rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h
      exact Or.inr ⟨hfull.2 _ hp,(Nat.factorization_lt _ hfull.1).trans_le (by omega)⟩
  rw [← prod_attach P (fun p : ℕ => ∑ k ∈ cubePowers K, ((p:ℝ)^(-σ))^k)]
  change _ ≤ ∏ p : P, ∑ k ∈ cubePowers K, ((p.val:ℝ)^(-σ))^k
  rw [prod_univ_sum (fun _ : P => cubePowers K) (fun p k => ((p.val:ℝ)^(-σ))^k)]
  apply le_trans (b:=∑ z ∈ A.image f, g z)
  · rw [sum_image hi]
    exact (sum_congr rfl (fun n hn => (he n hn).symm)).le
  · exact sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => prod_nonneg fun _ _ => by positivity)

theorem cube_geometric {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∑ k ∈ cubePowers K, ((p:ℝ)^(-σ))^k ≤
      exp ((1-(2:ℝ)^(-σ))⁻¹ * (p:ℝ)^(-σ*3)) := by
  let x := (p:ℝ)^(-σ)
  let y := (2:ℝ)^(-σ)
  have hxy : x ≤ y := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le)
    (by linarith)
  have hy : y < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : 0 < 1-x := sub_pos.mpr (hxy.trans_lt hy)
  have hu : ∑ k ∈ range K, x^k ≤ (1-y)⁻¹ := by
    apply le_trans _ (inv_anti₀ (sub_pos.mpr hy) (sub_le_sub_left hxy 1))
    rw [← one_div,le_div_iff₀ hx1,geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  have he : ∑ k ∈ Ico 3 (K+3), x^k = x^3 * ∑ k ∈ range K, x^k := by
    rw [range_eq_Ico,mul_sum]
    simpa only [pow_add,zero_add] using (sum_Ico_add (fun i => x^i) 0 K 3).symm
  change ∑ k ∈ cubePowers K, x^k ≤ _
  rw [cubePowers,sum_insert (by simp),pow_zero,he,add_comm]
  apply le_trans _ (Real.add_one_le_exp _)
  exact add_le_add ((mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ x^3)).trans_eq
    (by rw [mul_comm]; congr 1; unfold x; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num)) le_rfl

theorem cube_uniform {σ : ℝ} (hσ : 1 < σ*3) :
    ∃ C : ℝ, ∀ A : Finset ℕ, (∀ n ∈ A, CubeFull n) → ∑ n ∈ A, (n:ℝ)^(-σ) ≤ C := by
  have hσ0 : 0 < σ := by linarith
  let c := (1-(2:ℝ)^(-σ))⁻¹
  have hc : 0 < c := inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (by linarith)))
  have hs := Real.summable_nat_rpow.mpr (show -σ*3 < -1 by linarith)
  refine ⟨exp (c * ∑' n : ℕ, (n:ℝ)^(-σ*3)),?_⟩
  intro A hA
  let P := A.biUnion Nat.primeFactors
  let K := A.sup id
  have h (n : ℕ) (hn : n ∈ A) : CubeFull n ∧ n.primeFactors ⊆ P ∧ n ≤ K :=
    ⟨hA n hn,subset_biUnion_of_mem _ hn,le_sup (f:=id) hn⟩
  apply (cube_euler σ h).trans
  apply le_trans (b:=∏ p ∈ P, exp (c*(p:ℝ)^(-σ*3)))
  · apply prod_le_prod₀ (fun p _ => sum_nonneg fun _ _ => by positivity)
    intro p hp
    obtain ⟨n,_,hn⟩ := mem_biUnion.mp hp
    exact cube_geometric hσ0 (Nat.prime_of_mem_primeFactors hn) K
  rw [← Real.exp_sum,← mul_sum]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun _ _ => by positivity)) hc.le)

theorem equation_12_3 {ε : ℝ} (he : 0 < ε) (he' : ε < 6) :
    Summable fun n : ℕ => if CubeFull n then qDecay 2 (ε/6) n else 0 := by
  let σ := (1:ℝ)/(2+ε/6)
  have hσ : 1 < σ*3 := by
    unfold σ
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨C,hC⟩ := cube_uniform hσ
  apply summable_of_sum_le (c:=C)
  · intro n
    simp only [Pi.zero_apply]
    unfold qDecay; split <;> positivity
  intro A
  rw [← sum_filter]
  simpa only [qDecay,Nat.cast_ofNat,σ,neg_div] using hC (A.filter CubeFull)
    (fun _ hn => (mem_filter.mp hn).2)

end GroupIntersective
