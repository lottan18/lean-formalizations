import Progressions.PSZBox
import Progressions.DenseModel
import Progressions.BoundedNarrow
import Progressions.PrimeLattice
import Maynard.Conclusions
import Lean.Util.CollectAxioms

/-!
# Recurrence, transference, and progressions

Reusable statements from the two prime progression formalizations. The proofs below
specialize the indicated theorems. See NAMED_RESULTS.md for the underlying arguments,
the range of the concatenation result, and the third-party Lean contributions.
-/

open Finset Filter MeasureTheory Polynomial
noncomputable section
namespace Progressions.Named

/-! ## Polynomial recurrence -/

/-- Polynomial van der Waerden. A common finite set of base points and steps works
for every colouring of the ring with the given finite palette. -/
theorem polynomial_van_der_waerden {R : Type} [CommRing R]
    (s : Finset R[X]) (hs : ∀ p ∈ s, p.eval 0 = 0) (C : Type) [Fintype C] :
    ∃ (B : Finset R) (T : Finset ℕ), ∀ χ : R → C,
      ∃ x ∈ B, ∃ n ∈ T, 0 < n ∧ ∀ p ∈ s, χ (x + p.eval (n : R)) = χ x :=
  PSZ.Color.vdW s hs C

/-- Bergelson–Leibman polynomial multiple recurrence, in positive lower mean.
The action is by the additive group of a ring free of finite rank over ℤ.
Adjoining the zero polynomial includes the original event in the intersection. -/
theorem polynomial_multiple_recurrence {Ω R ι : Type}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [CommRing R] [Countable R] [Module.Finite ℤ R] [Module.Free ℤ R] [Fintype ι]
    (S : PSZ.System R μ) {E : Set Ω} (hE : MeasurableSet E) (hμ : 0 < μ.real E)
    (P : ι → R[X]) (hp : ∀ i, (P i).eval 0 = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c ≤ (∑ n ∈ Icc 1 N,
        μ.real (E ∩ ⋂ i, S.move ((P i).eval (n : R)) ⁻¹' E)) / N := by
  let Q : Option ι → R[X] := fun i => Option.elim i 0 P
  have hQ (i) : (Q i).eval 0 = 0 := by cases i <;> simp [Q, hp]
  obtain ⟨c,hc,K,hK⟩ := S.recurrence.2 E hE hμ _ Q hQ
  have hit (n : ℕ) :
      S.hit E (fun i => (Q i).eval (n : R)) = E ∩ ⋂ i, S.move ((P i).eval (n : R)) ⁻¹' E := by
    ext x
    simp only [PSZ.System.hit, Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨by simpa [Q,S.zero] using h none, fun i => h (some i)⟩
    · rintro ⟨hx,h⟩ (_|i)
      · simpa [Q,S.zero] using hx
      · exact h i
  refine ⟨c,hc,eventually_atTop.2 ⟨K,fun N hN => ?_⟩⟩
  simpa only [hit] using hK N hN

/-- The finite coefficient grid used to obtain a count uniform in the dilation. -/
theorem coefficient_grid {d D k : ℕ} (c : Fin k → PrimeLattice.GridIndex d D)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℕ, 0 < m ∧ PrimeLattice.PolynomialGridRecurrence m ρ c :=
  PSZ.polynomial_grid d D k c ρ hρ

/-- Varnavides averaging for the rescaled family P(Wy)/W. Both the lower bound
and the threshold for M are uniform in W, the modulus N, and the function g. -/
theorem uniform_polynomial_count {d k : ℕ} (P : Family d k) (hp : Vanishes P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, ∀ W N : ℕ, ∀ [NeZero N], 0 < W →
      ∀ g : Box d N → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → δ ≤ mass g → c ≤ avg P W M g :=
  theorem_E hp δ hδ

/-- Multidimensional polynomial Szemerédi in integer boxes. The base belongs to A.
The bound M for the positive step is independent of the side length. -/
theorem polynomial_szemeredi {d k : ℕ} (P : Fin k → Fin d → ℤ[X])
    (hp : ∀ j i, (P j i).eval 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Fin d → ℕ),
      (∀ z ∈ A, ∀ i, z i ≤ N) → δ * (N : ℝ)^d ≤ A.card →
      ∃ x ∈ A, (∀ i, 0 < x i) ∧ ∃ t : ℕ, 0 < t ∧ t ≤ M ∧
        ∀ j, ∃ z ∈ A, ∀ i, (z i : ℤ) = x i + (P j i).eval (t : ℤ) := by
  let Q : Family d (k+1) := Fin.cons (α := fun _ => Fin d → ℤ[X]) 0 P
  have hQ : Vanishes Q := by
    intro j
    cases j using Fin.cases <;> simp [Q,hp]
  obtain ⟨M,hM,h⟩ := PSZ.polynomial_szemeredi Q hQ hδ
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with N hN
  intro A ha hm
  obtain ⟨x,t,⟨hx,ht,hz⟩,ht'⟩ := hN A ha hm
  obtain ⟨z,ha',he⟩ := hz 0
  have he' : z = x := by ext i; simpa [Q] using he i
  exact ⟨x,he' ▸ ha',hx,t,ht,ht',fun j => by simpa only [Q,Fin.cons_succ] using hz j.succ⟩

/-- Multidimensional Szemerédi for a finite set of integer vectors.
One may take negative coordinates in the set of directions. -/
theorem multidimensional_szemeredi {d : ℕ} (V : Finset (Fin d → ℤ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Fin d → ℕ),
      (∀ z ∈ A, ∀ i, z i ≤ N) → δ * (N : ℝ)^d ≤ A.card →
      ∃ x ∈ A, ∃ t : ℕ, 0 < t ∧ t ≤ M ∧
        ∀ v ∈ V, ∃ z ∈ A, ∀ i, (z i : ℤ) = x i + v i * t := by
  let P : Family d V.card := fun j i => C ((V.equivFin.symm j).val i) * X
  obtain ⟨M,hM,h⟩ := polynomial_szemeredi P (by simp [P]) hδ
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with N hN
  intro A ha hm
  obtain ⟨x,hx,_,t,ht,ht',hz⟩ := hN A ha hm
  refine ⟨x,hx,t,ht,ht',fun v hv => ?_⟩
  simpa [P] using hz (V.equivFin ⟨v,hv⟩)

private def line (n : ℕ) : Vec 1 := fun _ => n

private lemma line_injective : Function.Injective line :=
  fun _ _ e => congrFun e 0

/-- Finite Szemerédi, with a positive common difference bounded in terms of k and δ. -/
theorem szemeredi (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Icc 1 N → δ * N ≤ A.card →
      ∃ x ∈ A, ∃ t : ℕ, 0 < t ∧ t ≤ M ∧ ∀ j < k, x + j * t ∈ A := by
  let P : Family 1 k := fun j _ => C (j.val : ℤ) * X
  obtain ⟨M,hM,h⟩ := polynomial_szemeredi P (by simp [P]) hδ
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with N hN
  intro A ha hm
  have hi : ∀ z ∈ A.image line, ∀ i, z i ≤ N := by
    intro z hz i
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact (mem_Icc.mp (ha hn)).2
  obtain ⟨x,hx,_,t,ht,ht',hz⟩ := hN (A.image line) hi
    (by rwa [card_image_of_injective _ line_injective,pow_one])
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
  refine ⟨a,ha',t,ht,ht',fun j hj => ?_⟩
  obtain ⟨z,hz',he⟩ := hz ⟨j,hj⟩
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz'
  have e : b = a + j * t := by apply Int.ofNat_inj.mp; simpa [P,line] using he 0
  exact e ▸ hb

/-! ## Finite transference -/

/-- The dense model theorem on an arbitrary nonempty finite space with uniform measure.
The orthogonality hypothesis includes the empty product. The constants K and η depend
only on ε. We transport the box version along a bijection. -/
theorem dense_model {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ (α : Type*) [Fintype α] [Nonempty α],
    ∀ F : Set (α → ℝ), (∀ u ∈ F, ∀ x, |u x| ≤ 1) →
    ∀ ν : α → ℝ, (∀ j : ℕ, j ≤ K → ∀ U : Fin j → α → ℝ, (∀ i, U i ∈ F) →
      |(∑ x, (ν x - 1) * ∏ i, U i x) / Fintype.card α| ≤ η) →
    ∀ f : α → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
      ∃ g : α → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
        ∀ u ∈ F, |(∑ x, (f x - g x) * u x) / Fintype.card α| ≤ ε := by
  classical
  obtain ⟨K,η,hη,h⟩ := Model.theorem_D hε
  refine ⟨K,η,hη,?_⟩
  intro α _ _ F hF ν hν f hf
  let n := Fintype.card α
  let : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : Box 1 n ≃ α := Fintype.equivOfCardEq (by simp [Box,ZMod.card,n])
  let G := (fun u : α → ℝ => u ∘ e) '' F
  have hG : ∀ u ∈ G, ∀ x, |u x| ≤ 1 := by
    rintro _ ⟨u,hu,rfl⟩ x
    exact hF u hu (e x)
  have ho : Model.Orthogonal (ν ∘ e) G K η := by
    intro j hj U hU
    choose V hV he using hU
    have eq : U = fun i => V i ∘ e := funext fun i => (he i).symm
    rw [eq]
    unfold Model.bias Model.corr mass
    simp only [pow_one,Function.comp_apply]
    rw [e.sum_comp (fun x => (ν x - 1) * ∏ i, V i x)]
    exact hν j hj V hV
  obtain ⟨g,hg,hg'⟩ := h 1 n G hG _ ho (f ∘ e) (fun x => hf (e x))
  refine ⟨g ∘ e.symm,fun x => hg (e.symm x),fun u hu => ?_⟩
  rw [← e.sum_comp (fun x => (f x - (g ∘ e.symm) x) * u x)]
  simpa [Function.comp_def,Model.corr,mass] using hg' (u ∘ e) ⟨u,hu,rfl⟩

/-- Gowers–Cauchy–Schwarz for the local cube with a common translation in a finite
abelian group and two independent samples per coordinate. -/
theorem gowers_cauchy_schwarz {I J G : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype G] [AddCommGroup G] (D : (I → J) → G) (F : (I → Bool) → G → ℝ) :
    |GCS.cube D F| ^ Fintype.card (I → Bool) ≤ ∏ v, |GCS.cube D (fun _ => F v)| :=
  GCS.gcs D F

/-- Bounded multiaffine case of concatenation used in the prime lattice proof,
following Kravitz–Kuca–Leng. The repetition count precedes the accuracy. -/
theorem bounded_concatenation (d m s : ℕ) (hd : 0 < d) (hm : 0 < m) (hs : 0 < s) :
    ∃ t : ℕ, 0 < t ∧ ∀ a : ℝ, 0 < a → ∃ κ : ℝ, 0 < κ ∧
    ∀ᶠ H : ℕ in atTop, ∀ M N V : ℕ, ∀ [NeZero N], H^(2*m+1) ≤ M →
    ∀ (Q : Reference.Slopes s d) (μ : Fin s → PET.Mon),
      Reference.Eligible m V Q → Reference.Selection Q μ →
      Repair.Concatenation M H (Reference.variableBox N H m Q) (Reference.fixedBox N t Q μ) a κ :=
  BoundedSplit.narrow d m s hd hm hs

/-! ## Progressions in the primes -/

/-- One-dimensional narrow polynomial progressions in dense subsets of the primes.
This is the specialization of the lattice theorem with all directions equal to one
and an extra zero polynomial, so the base itself belongs to A. -/
theorem polynomial_progressions_in_primes {k : ℕ} (P : Fin k → ℤ[X])
    (hp : ∀ j, (P j).eval 0 = 0) :
    ∃ L : ℕ, 0 < L ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Nat.primesLE N → δ * Nat.primeCounting N ≤ A.card →
    ∃ x ∈ A, ∃ t : ℕ, 0 < t ∧ (t : ℝ) < Real.log N ^ L ∧
      ∀ j, ∃ z ∈ A, (z : ℤ) = x + (P j).eval (t : ℤ) := by
  let Q : Fin (k+1) → ℤ[X] := Fin.cons (α := fun _ => ℤ[X]) 0 P
  have hQ : ∀ j, (Q j).eval 0 = 0 := by
    intro j
    cases j using Fin.cases <;> simp [Q,hp]
  obtain ⟨L,hL,h⟩ := Lattice.theorem_1 1 (by decide) k Q (fun _ _ => 1) hQ
    (fun _ _ _ _ _ => rfl)
  refine ⟨L,hL,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ] with N hN
  intro A ha hm
  have hi : A.image line ⊆ primeBox 1 N := by
    intro z hz
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hz
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp (ha ha')
    exact (mem_primeBox _).mpr ⟨fun _ => hp',fun _ => hle⟩
  obtain ⟨x,t,⟨_,ht,hz⟩,ht'⟩ := hN (A.image line) hi
    (by rwa [Lattice.box_card,pow_one,card_image_of_injective _ line_injective])
  obtain ⟨z,hz',he⟩ := hz 0
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hz'
  have ea : a = x 0 := by simpa [line,vectorFamily,Q] using he 0
  refine ⟨a,ha',t,ht,ht',fun j => ?_⟩
  obtain ⟨w,hw,hw'⟩ := hz j.succ
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  exact ⟨b,hb,by simpa [ea,line,vectorFamily,Q] using hw' 0⟩

/-- The relative Green–Tao theorem with a strict polylogarithmic bound
on the common difference. The exponent is chosen before the density. -/
theorem green_tao (k : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Nat.primesLE N → δ * Nat.primeCounting N ≤ A.card →
    ∃ x ∈ A, ∃ t : ℕ, 0 < t ∧ (t : ℝ) < Real.log N ^ L ∧
      ∀ j < k, x + j * t ∈ A := by
  let P : Fin k → ℤ[X] := fun j => C (j.val : ℤ) * X
  obtain ⟨L,hL,h⟩ := polynomial_progressions_in_primes P (by simp [P])
  refine ⟨L,hL,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ] with N hN
  intro A ha hm
  obtain ⟨x,hx,t,ht,ht',hz⟩ := hN A ha hm
  refine ⟨x,hx,t,ht,ht',fun j hj => ?_⟩
  obtain ⟨z,hz',he⟩ := hz ⟨j,hj⟩
  have e : z = x + j * t := by apply Int.ofNat_inj.mp; simpa [P] using he
  exact e ▸ hz'

/-- A progression of primes of any prescribed length, starting above any given bound. -/
theorem prime_progressions (k B : ℕ) :
    ∃ x t : ℕ, B < x ∧ 0 < t ∧ ∀ j < k, (x + j * t).Prime := by
  obtain ⟨_,_,h⟩ := green_tao (B+1+k)
  obtain ⟨N,hN⟩ := (h 1 zero_lt_one).exists
  obtain ⟨x,_,t,ht,_,hp⟩ := hN (Nat.primesLE N) Subset.rfl
    (by rw [Nat.primesLE_card_eq_primeCounting,one_mul])
  refine ⟨x+(B+1)*t,t,?_,ht,fun j hj => ?_⟩
  · have hle := Nat.mul_le_mul_left (B+1) ht
    omega
  · rw [add_assoc,← add_mul]
    exact (Nat.mem_primesLE.mp (hp (B+1+j) (by omega))).2

/-! ## Bounded gaps

The counting result comes from the Maynard weights and the bundled proof of
Bombieri–Vinogradov. For the numerical bound 246 the sieve also uses the
length-50 certificate from Axiom Math's PrimeGapsLib. -/

/-- Positive-density selection among the translates counted in (1.1)
gives a single set of shifts with arbitrarily large prime translates. -/
theorem fixed_prime_shifts {H : Finset ℕ} {m : ℕ} {ε : ℝ} (h : Twins.Count H m ε) :
    ∃ S ⊆ H, S.card = m+1 ∧ ∀ B : ℕ, ∃ x : ℕ, B < x ∧ ∀ a ∈ S, (x+a).Prime := by
  obtain ⟨S,hs,δ,hd,hδ⟩ := Twins.fixed_shifts h
  obtain ⟨hS,hcard⟩ := mem_powersetCard.mp hs
  obtain ⟨c,hc,hc'⟩ := h
  refine ⟨S,hS,hcard,fun B => ?_⟩
  have hl := log_small H.card (show (0:ℝ) < 1 by norm_num)
    (show 0 < δ*c/((B:ℝ)+2) by positivity)
  obtain ⟨N,hN,hn,hpos,hlog⟩ := (hδ.and_eventually
    (hc'.and ((log_large 0).and hl))).exists
  rw [Real.rpow_one,div_mul_eq_mul_div] at hlog
  have hcount : (B:ℝ)+2 ≤ (Twins.selected H m ε S N).card := by
    apply le_trans _ ((mul_le_mul_of_nonneg_left hn hd.le).trans hN)
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),← mul_assoc]
    exact (le_div_iff₀' (by positivity)).mp hlog
  by_contra! hbad
  have hi : Twins.selected H m ε S N ⊆ range (B+1) := by
    intro x hx
    apply mem_range.mpr
    by_contra! hle
    obtain ⟨a,ha,hn'⟩ := hbad x hle
    exact hn' ((mem_filter.mp hx).2 a ha)
  have hle := card_le_card hi
  rw [card_range] at hle
  have : B+2 ≤ (Twins.selected H m ε S N).card := by exact_mod_cast hcount
  omega

/-- Maynard–Tao for sufficiently long admissible tuples. A fixed subtuple of
size m+1 has arbitrarily large translates consisting entirely of primes. -/
theorem maynard_tao (m : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ H : Finset ℕ, H.card = k → Twins.Admissible H →
      ∃ S ⊆ H, S.card = m+1 ∧ ∀ B : ℕ, ∃ x : ℕ, B < x ∧ ∀ a ∈ S, (x+a).Prime := by
  filter_upwards [Twins.theorem_B m] with k hk
  intro H hcard hH
  obtain ⟨_,_,hc⟩ := hk H hcard hH
  exact fixed_prime_shifts hc

/-- Arbitrarily large translates of a fixed set of m+1 shifts are all prime. -/
theorem prime_clusters (m : ℕ) :
    ∃ S : Finset ℕ, S.card = m+1 ∧ ∀ B : ℕ, ∃ x : ℕ, B < x ∧ ∀ a ∈ S, (x+a).Prime := by
  obtain ⟨k,hk⟩ := (maynard_tao m).exists
  obtain ⟨H,hH,hk'⟩ := PrimeGaps.S2mSmooth.exists_admissible_card k
  have ha : Twins.Admissible H := by
    intro p hp
    obtain ⟨a,ha⟩ := hH p hp
    exact ⟨a,fun b hb he => ha b hb (Eq.symm he)⟩
  obtain ⟨S,_,hS⟩ := hk H hk' ha
  exact ⟨S,hS⟩

/-- A fixed positive difference at most 246 occurs for arbitrarily large pairs
of primes. The pair may have primes between its endpoints. -/
theorem bounded_prime_gaps :
    ∃ b : ℕ, 0 < b ∧ b ≤ 246 ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p+b).Prime := by
  obtain ⟨ε,he,h⟩ := Twins.fifty _ Twins.engelsma50_card Twins.engelsma50_admissible
  obtain ⟨H,_,_,hd,_,_,hc⟩ := Twins.engelsma50_polymath he h
  obtain ⟨S,hs,hcard,hS⟩ := fixed_prime_shifts hc
  have pair : ∃ a b : ℕ, a < b ∧ S = {a,b} := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
    rcases lt_or_gt_of_ne hab with hl | hl
    · exact ⟨a,b,hl,rfl⟩
    · exact ⟨b,a,hl,by rw [pair_comm]⟩
  obtain ⟨a,b,hab,rfl⟩ := pair
  have ha : a ∈ ({a,b} : Finset ℕ) := by simp
  have hb : b ∈ ({a,b} : Finset ℕ) := by simp
  have hbound := hd a (hs ha) b (hs hb)
  refine ⟨b-a,by omega,by omega,fun B => ?_⟩
  obtain ⟨x,hx,hp⟩ := hS B
  exact ⟨x+a,by omega,hp a ha,by rw [show x+a+(b-a) = x+b by omega]; exact hp b hb⟩

/-- A fixed gap of at most 246 occurs infinitely often between consecutive primes.
Take the next prime and apply finite pigeonhole to the possible gaps. -/
theorem consecutive_prime_gaps :
    ∃ b : ℕ, 0 < b ∧ b ≤ 246 ∧ ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ (p+b).Prime ∧
      ∀ q : ℕ, p < q → q < p+b → ¬ q.Prime := by
  classical
  obtain ⟨b,hb,hu,h⟩ := bounded_prime_gaps
  have hall : ∃ᶠ B : ℕ in atTop, ∃ a ∈ Icc 1 246,
      ∃ p : ℕ, B < p ∧ p.Prime ∧ (p+a).Prime ∧
        ∀ q : ℕ, p < q → q < p+a → ¬ q.Prime := by
    apply Eventually.frequently
    apply Eventually.of_forall
    intro B
    obtain ⟨p,hp,hp',hb'⟩ := h B
    have hex : ∃ a : ℕ, 0 < a ∧ (p+a).Prime := ⟨b,hb,hb'⟩
    obtain ⟨hpos,ha⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex,mem_Icc.mpr ⟨hpos,(Nat.find_min' hex ⟨hb,hb'⟩).trans hu⟩,
      p,hp,hp',ha,fun q hpq hq hq' => ?_⟩
    exact Nat.find_min hex (show q - p < Nat.find hex by omega)
      ⟨by omega,by rwa [Nat.add_sub_of_le hpq.le]⟩
  obtain ⟨a,ha,hr⟩ := (frequently_exists_finset _).mp hall
  refine ⟨a,(mem_Icc.mp ha).1,(mem_Icc.mp ha).2,fun B => ?_⟩
  obtain ⟨C,⟨p,hp,hp'⟩,hc⟩ := (hr.and_eventually (eventually_ge_atTop B)).exists
  exact ⟨p,hc.trans_lt hp,hp'⟩

end Progressions.Named

/- Check the transitive axiom dependencies when compiling the module. -/
open Lean Elab Command Progressions.Named in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let exports := #[``polynomial_van_der_waerden, ``polynomial_multiple_recurrence,
    ``coefficient_grid, ``uniform_polynomial_count, ``polynomial_szemeredi,
    ``multidimensional_szemeredi, ``szemeredi, ``dense_model, ``gowers_cauchy_schwarz,
    ``bounded_concatenation, ``polynomial_progressions_in_primes, ``green_tao,
    ``prime_progressions, ``fixed_prime_shifts, ``maynard_tao, ``prime_clusters,
    ``bounded_prime_gaps, ``consecutive_prime_gaps]
  for name in exports do
    let unexpected := (← collectAxioms name).filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axiom dependencies for {name} {unexpected}"
  logInfo m!"Checked the transitive axiom dependencies of {exports.size} named results."
