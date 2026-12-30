import FunctionFieldSarkozy.TailOrient

/-! Lemma 9.2. Symmetry of the three moduli and decay in the maximum degree. -/
namespace FunctionFieldSarkozy.Paper.Tail
open Polynomial Finset Filter Real
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [Fintype K] {m : ℕ} {r : K[X]} {D : ℝ}

def rotate (p : Three K) : Three K := (p.2.1,p.2.2,p.1)

def valid (r : K[X]) (p : Three K) : Prop :=
  p.1.Monic ∧ Squarefree p.1 ∧ p.2.1.Monic ∧ Squarefree p.2.1 ∧
  p.2.2.Monic ∧ Squarefree p.2.2 ∧ p.1 ∣ r*p.2.1*p.2.2 ∧
  p.2.1 ∣ r*p.2.2*p.1 ∧ p.2.2 ∣ r*p.1*p.2.1

def highest (p : Three K) := max p.1.natDegree (max p.2.1.natDegree p.2.2.natDegree)

omit [Fintype K] in
theorem rotate_valid {p : Three K} (h : valid r p) : valid r (rotate p) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  exact ⟨h3,h4,h5,h6,h1,h2,h8,h9,h7⟩

omit [Fintype K] in
theorem rotate_highest (p : Three K) : highest (rotate p) = highest p := by
  simp only [highest,rotate]
  omega

theorem mass_rotate (r : K[X]) (p : Three K) : mass r (rotate p) = mass r p := by
  simp only [mass,rotate]
  ring

theorem oriented_part (hd : Series.DivisorLimit K m D) (hr : Good m r)
    (U : Finset (Three K)) (hu : ∀ p ∈ U, valid r p ∧ highest p = m)
    (g : Three K → Three K) (hg : Function.Injective g)
    (hg' : ∀ p, valid r p → valid r (g p)) (hh : ∀ p, highest (g p) = highest p)
    (hw : ∀ p, mass r (g p) = mass r p) :
    ∑ p ∈ U, (if (g p).1.natDegree = m then mass r p else 0) ≤
      D^23 * (L K m)^2 / (Fintype.card K:ℝ)^m := by
  rw [← sum_filter]
  let V := U.filter (fun p => (g p).1.natDegree = m)
  have he : ∑ p ∈ V, mass r p = ∑ p ∈ V.image g, mass r p := by
    rw [sum_image hg.injOn]
    exact sum_congr rfl (fun p _ => (hw p).symm)
  apply he.trans_le
  apply oriented_sum hd hr
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,_,h9⟩ := hg' x (hu x h₁).1
  have h := (hh x).trans (hu x h₁).2
  unfold highest at h
  exact ⟨⟨h1,h2,h₂.le⟩,⟨h3,h4,by omega⟩,⟨h5,h6,by omega⟩,h₂,h7,h9⟩

private theorem select_max {a b c m : ℕ} (h : max a (max b c) = m) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ (if a = m then x else 0) + (if b = m then x else 0) + (if c = m then x else 0) := by
  split_ifs <;> first | omega | linarith

theorem shell_sum (hd : Series.DivisorLimit K m D) (hr : Good m r)
    (U : Finset (Three K)) (hu : ∀ p ∈ U, valid r p ∧ highest p = m) :
    ∑ p ∈ U, mass r p ≤ 3 * (D^23 * (L K m)^2 / (Fintype.card K:ℝ)^m) := by
  have hi : Function.Injective (rotate (K:=K)) := by
    rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
    simpa [rotate,and_assoc,and_comm,and_left_comm] using h
  have h1 := oriented_part hd hr U hu id Function.injective_id (fun _ h => h)
    (fun _ => rfl) (fun _ => rfl)
  have h2 := oriented_part hd hr U hu rotate hi (fun _ => rotate_valid)
    rotate_highest (mass_rotate _)
  have h3 := oriented_part hd hr U hu (rotate ∘ rotate) (hi.comp hi)
    (fun _ h => rotate_valid (rotate_valid h)) (fun p => by simp [rotate_highest])
    (fun p => by simp [mass_rotate])
  rw [show ∀ t : ℝ, 3*t = t+t+t from fun t => by ring]
  apply le_trans _ (add_le_add (add_le_add h1 h2) h3)
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p h
  have hn : 0 ≤ mass r p := mul_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg (tau_pos _).le _) (W_pos _).le)
      (W_pos _).le) (W_pos _).le
  have he := (hu p h).2
  exact select_max he hn

theorem shell_bound (K : Type*) [Field K] [Fintype K] {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ (r : K[X]) (U : Finset (Three K)), Good m r →
      (∀ p ∈ U, valid r p ∧ highest p = m) →
      ∑ p ∈ U, mass r p ≤ (Fintype.card K:ℝ)^((m:ℝ)*(δ-1)) := by
  let q := (Fintype.card K:ℝ)
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp : 0 < q := by linarith
  have hd : 0 < δ/26 := by positivity
  filter_upwards [Series.divisor_limit K hd,absorb (6*q) 0 hq hd (by positivity),
    eventually_ge_atTop 1] with m hD h h1
  intro r U hr hu
  let D := q^((m:ℝ)*(δ/26))
  have hD' : 0 < D := by unfold D; positivity
  have hm : (1:ℝ) ≤ m := by exact_mod_cast h1
  have hh := L_pos K m
  rw [mul_zero,rpow_zero,mul_one,zero_add] at h
  have hl : 3*L K m ≤ D := by
    apply le_trans _ h
    change 3*(((m:ℝ)+1)*q) ≤ _
    nlinarith
  have h3 : 3 ≤ D := le_trans (by unfold L; unfold q at *; nlinarith) hl
  apply (shell_sum hD hr U hu).trans
  calc
    _ ≤ D * (D^23 * D^2 / q^m) := by
      change 3 * (D^23 * (L K m)^2 / q^m) ≤ _
      gcongr
      linarith
    _ = D^26 / q^m := by ring
    _ = _ := by
      unfold D
      rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast q m,← Real.rpow_sub hp]
      push_cast
      congr 1
      ring

end
end FunctionFieldSarkozy.Paper.Tail
