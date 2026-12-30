import FunctionFieldBourgain.ECSone

/-! Single-prime version of the conditioning step. At the larger moment
orders that suffice for the application, one prime of degree ⌈n/k⌉
gives a contracting recurrence. Use the same Jacobian, singular count
and lifting bound as in KLZ, Lemmas 2.1 and 4.3. -/
noncomputable section
namespace FunctionFieldBourgain.EC
set_option maxHeartbeats 300000
open Polynomial Finset LLWProof Filter
open scoped Classical
variable {F ι I : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype I] {p k n m s : ℕ}
    [Fact p.Prime] [CharP F p] {r : ι → ℕ} {w z : F[X]}

abbrev Keys (p : ℕ) (r : ι → ℕ) := ↥(independent p r)
abbrev degrees (p : ℕ) (r : ι → ℕ) (i : Keys p r) := i.val
abbrev rankSize (p : ℕ) (r : ι → ℕ) := Fintype.card (Keys p r)
abbrev height (p : ℕ) (r : ι → ℕ) := (independent p r).sup id

def heads (F : Type*) [Field F] [Fintype F] (p : ℕ) (r : ι → ℕ) (n : ℕ) :=
  Fintype.piFinset (fun _ : Keys p r => ball F n)

def jacDet (w : F[X]) (d : I → ℕ) (x : I → F[X]) := (powerJac w d x).det

def regular (p : ℕ) (r : ι → ℕ) (n : ℕ) (w : F[X]) :=
  (heads F p r n).filter fun x => jacDet w (degrees p r) x ≠ 0

def singular (p : ℕ) (r : ι → ℕ) (n : ℕ) (w : F[X]) :=
  (heads F p r n).filter fun x => jacDet w (degrees p r) x = 0

omit [Fact p.Prime] in
theorem heads_card (F : Type*) [Field F] [Fintype F] (p : ℕ) (r : ι → ℕ) (n : ℕ) :
    (heads F p r n).card = (Fintype.card F)^(rankSize p r*n) := by
  rw [heads,Fintype.card_piFinset,prod_const,card_univ,card_ball,← pow_mul,Nat.mul_comm]

omit [Fact p.Prime] in
lemma degree_le_height (i : Keys p r) : degrees p r i ≤ height p r :=
  le_sup (f:=id) i.property

omit [Fact p.Prime] in
lemma weight_le (p : ℕ) (r : ι → ℕ) :
    weight p r ≤ rankSize p r * height p r := by
  rw [weight,← sum_coe_sort (independent p r) (fun i => i)]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    (sum_le_sum (s:=univ) fun i _ => degree_le_height (p:=p) (r:=r) i)

omit [Fact p.Prime] [Fintype F] [CharP F p] in
lemma det_rank {E : Type*} [Field E] {M : Matrix I I E} (h : M.det = 0) :
    M.rank < Fintype.card I := by
  by_contra! hh
  have he := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at he
  rw [Matrix.rank] at hh
  have hz : Module.finrank E M.mulVecLin.ker = 0 := by omega
  have hi := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  have hm := (Matrix.mulVec_injective_iff_isUnit (A:=M)).mp hi
  exact ((Matrix.isUnit_iff_isUnit_det M).mp hm).ne_zero h


omit [Fact p.Prime] [CharP F p] in
theorem regular_mem {x : Keys p r → F[X]} :
    x ∈ regular p r n w ↔ x ∈ heads F p r n ∧ jacDet w (degrees p r) x ≠ 0 := by
  unfold regular
  rw [mem_filter]
omit [Fact p.Prime] [CharP F p] in
theorem singular_mem {x : Keys p r → F[X]} :
    x ∈ singular p r n w ↔ x ∈ heads F p r n ∧ jacDet w (degrees p r) x = 0 := by
  unfold singular
  rw [mem_filter]

omit [Fact p.Prime] [Fintype F] [CharP F p] in
theorem det_singular (hw : Irreducible w) {d : I → ℕ} {x : I → F[X]}
    (h : jacDet w d x = 0) : SingularAt hw d x := by
  let : Fact (Irreducible w) := ⟨hw⟩
  apply det_rank
  have he : derivativeMatrix d (AdjoinRoot.mk w ∘ x) = powerJac w d x := by
    ext a b
    simp [derivativeMatrix,powerJac]
  rw [he]
  exact h

theorem singular_bound (hw : Irreducible w) (hm : w.Monic) (hn : w.natDegree ≤ n)
    (hk : 0 < height p r) :
    (singular p r n w).card ≤ 2 * (height p r)^(rankSize p r) *
      (Fintype.card F)^((n-w.natDegree)*rankSize p r + w.natDegree*(rankSize p r-1)) := by
  let S := singular p r n w
  let x := fun t : S => t.val
  have hi (u) (hu : u ∈ ({w} : Finset F[X])) : Irreducible u := mem_singleton.mp hu ▸ hw
  have hr (u) (hu : u ∈ ({w} : Finset F[X])) (t : S) :
      SingularAt (hi u hu) (degrees p r) (x t) := by
    obtain rfl := mem_singleton.mp hu
    exact det_singular hw (singular_mem.mp t.property).2
  have hh := singular_crt (P:=n) (d:=degrees p r) (W:={w}) (fun u hu => show Monic u from mem_singleton.mp hu ▸ hm) hi
    (by simpa [totalModulus] using hn) hk degree_le_height (fun i => independent_pos i.property)
    Subtype.val_injective (independent_nz F r) x Subtype.val_injective
    (fun t j => Fintype.mem_piFinset.mp (singular_mem.mp t.property).1 j) hr
  simpa only [card_singleton,pow_one,totalModulus,prod_singleton,Fintype.card_coe,S] using hh

def conditioned (p : ℕ) (r : ι → ℕ) (n : ℕ) (w z : F[X]) (b : Keys p r → F[X]) :=
  (regular p r n w).filter fun x => ∀ i : Keys p r,
    w^i.val ∣ (∑ j, (x j + -z)^i.val) - b i


omit [Fact p.Prime] [CharP F p] in
theorem conditioned_mem {x : Keys p r → F[X]} {b : Keys p r → F[X]} :
    x ∈ conditioned p r n w z b ↔ x ∈ regular p r n w ∧
    ∀ i : Keys p r, w^i.val ∣ (∑ j, (x j + -z)^i.val) - b i := by
  unfold conditioned
  rw [mem_filter]

theorem conditioned_bound (hw : Irreducible w) (hk : 0 < height p r)
    (hn : n ≤ height p r*w.natDegree) (b : Keys p r → F[X]) :
    (conditioned p r n w z b).card ≤
      (∏ i : Keys p r, i.val) * ((Fintype.card F)^w.natDegree)^
        (rankSize p r * height p r - weight p r) := by
  let S := conditioned p r n w z b
  have hmem (t : S) : t.val ∈ regular p r n w := (conditioned_mem.mp t.property).1
  have hx (u v : S) (h : ∀ i, w^(height p r*1-0) ∣ u.val i - v.val i) : u = v := by
    apply Subtype.ext
    funext i
    have hi (t : S) : (t.val i).degree < n :=
      mem_ball.mp (Fintype.mem_piFinset.mp (regular_mem.mp (hmem t)).1 i)
    apply sub_eq_zero.mp
    by_contra hh
    have hl := natDegree_le_of_dvd (h i) hh
    rw [natDegree_pow,mul_one,tsub_zero] at hl
    exact (not_lt_of_ge (hn.trans hl)) ((natDegree_lt_iff_degree_lt hh).mpr
      ((degree_sub_le _ _).trans_lt (max_lt (hi u) (hi v))))
  have hz (u : S) (i : Keys p r) : w^(i.val*1) ∣
      signedSum (signs F (fun _ : Keys p r => 1))
        (fun j => w^0 * u.val j + -z) i.val - b i := by
    simpa [signedSum,signs] using (conditioned_mem.mp u.property).2 i
  have hh := lemma_4_3 (d:=degrees p r) (p:=p) (J:=↥S) hw (by decide : 0 < 1) hk (fun i : Keys p r => independent_pos i.property)
    degree_le_height (independent_closed p r) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun u : S => u.val) (-z) b hx hz (fun u => (regular_mem.mp (hmem u)).2)
  have he : (∑ i : Keys p r, i.val) = weight p r := sum_coe_sort (independent p r) (fun i => i)
  simpa only [Fintype.card_coe,S,degrees,he,mul_zero,mul_one,add_zero] using hh

end FunctionFieldBourgain.EC
