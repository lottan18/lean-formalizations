import GroupIntersective.LocalProduct

/-! Appendix A. The fundamental lemma in the form used in the paper.
Only squarefree values of g occur, so they are written as products
of its prescribed prime values. The finite set I contains the support
of the sequence of weights. -/
noncomputable section
open Finset Polynomial Real
open scoped Classical
namespace GroupIntersective
namespace Sieve

def below (w : ℝ) := (smallPrimes w).filter fun p : ℕ => (p:ℝ) < w

@[simp] theorem mem_below {p : ℕ} {w : ℝ} :
    p ∈ below w ↔ p.Prime ∧ (p:ℝ) < w := by
  rw [below,mem_filter,mem_smallPrimes]
  exact ⟨fun ⟨⟨hp,_⟩,hl⟩ => ⟨hp,hl⟩,fun ⟨hp,hl⟩ => ⟨⟨hp,hl.le⟩,hl⟩⟩

def V (g : ℕ → ℝ) (w : ℝ) := ∏ p ∈ below w, (1 - g p)

def Dimension (g : ℕ → ℝ) (κ A z : ℝ) : Prop :=
  ∀ w : ℝ, 2 ≤ w → w ≤ z → V g w ≤ A * (log z / log w)^κ * V g z

def primeMass (g : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, g p

def squarefreeUpTo (D : ℝ) := (Icc 1 ⌊D⌋₊).filter Squarefree

def joint (E : ℕ → Set ℤ) (d : ℕ) (n : ℤ) : Prop := ∀ p ∈ d.primeFactors, n ∈ E p

def sifted (E : ℕ → Set ℤ) (z : ℝ) (n : ℤ) : Prop := ∀ p ∈ below z, n ∉ E p

/-- The application of Lemma A.1. We supply (A.1) at every upper
endpoint, as proved by equation_A_1 with the same constant. This is
the input for the beta-sieve proof in Google DeepMind's PaperLib.
No claim about arbitrary densities at a single endpoint is needed here. -/
def FundamentalLemma : Prop :=
  ∀ κ A : ℝ, 1 ≤ κ → 1 ≤ A → ∃ C : ℝ, 0 < C ∧
  ∀ (s D z : ℝ) (g : ℕ → ℝ) (E : ℕ → Set ℤ) (I : Finset ℤ)
    (a : ℤ → ℝ) (X : ℝ) (r : ℕ → ℝ),
    1 ≤ s → 1 ≤ D → z = D^(1/s) →
    (∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p < 1) →
    (∀ y, Dimension g κ A y) → (∀ n ∈ I, 0 ≤ a n) → 0 < X →
    (∀ d ∈ squarefreeUpTo D, (∑ n ∈ I with joint E d n, a n) = X * primeMass g d + r d) →
    |(∑ n ∈ I with sifted E z n, a n) - X * V g z| ≤
      C * (exp (-s) * X * V g z + ∑ d ∈ squarefreeUpTo D, |r d|)

def active (f : ℤ[X]) (U : ℝ) (q p : ℕ) : Prop :=
  (p:ℝ) ≤ U ∧ ¬ p ^ gamma f p ∣ q

def sievePrimes (f : ℤ[X]) (U : ℝ) (q : ℕ) :=
  (smallPrimes U).filter fun p => ¬ p ^ gamma f p ∣ q

def g (f : ℤ[X]) (U : ℝ) (q p : ℕ) : ℝ :=
  if active f U q p then (j f p:ℝ)/(p:ℝ)^gamma f p else 0

def E (f : ℤ[X]) (U : ℝ) (q : ℕ) (b : ℤ) (p : ℕ) : Set ℤ :=
  {m | active f U q p ∧ ((p ^ gamma f p:ℕ):ℤ) ∣ (derivative f).eval (b + q*m)}

variable {f : ℤ[X]} {U : ℝ} {q : ℕ} {b : ℤ}

theorem g_bounds (hd : 2 ≤ f.natDegree) (U : ℝ) (q : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ g f U q p ∧ g f U q p < 1 := by
  unfold g
  split
  · exact ⟨by positivity,sub_pos.mp (localFactor_pos hd hp)⟩
  · exact ⟨le_rfl,one_pos⟩

theorem V_bounds (hd : 2 ≤ f.natDegree) (U : ℝ) (q : ℕ) (w : ℝ) :
    0 < V (g f U q) w ∧ V (g f U q) w ≤ 1 := by
  have ht := fun p hp => g_bounds hd U q (mem_below.mp (hp : p ∈ below w)).1
  exact ⟨prod_pos fun p hp => sub_pos.mpr (ht p hp).2,
    prod_le_one₀ (fun p hp => (sub_pos.mpr (ht p hp).2).le)
      (fun p hp => sub_le_self _ (ht p hp).1)⟩

theorem V_eq (f : ℤ[X]) (hU : 0 < U) (q : ℕ) :
    V (g f U q) (2*U) = ∏ p ∈ sievePrimes f U q, localFactor f p := by
  have hs : (below (2*U)).filter (active f U q) = sievePrimes f U q := by
    ext p
    simp only [mem_filter,mem_below,sievePrimes,mem_smallPrimes,active]
    constructor
    · exact fun ⟨⟨hp,_⟩,hle,hd⟩ => ⟨⟨hp,hle⟩,hd⟩
    · exact fun ⟨⟨hp,hle⟩,hd⟩ => ⟨⟨hp,by linarith⟩,hle,hd⟩
  rw [V,← hs,prod_filter]
  apply prod_congr rfl
  intro p _
  unfold g localFactor
  split <;> simp

theorem sifted_iff (hU : 0 < U) (hb : Wq f U q b) (m : ℤ) :
    sifted (E f U q b) (2*U) m ↔ W f U (b + q*m) := by
  constructor
  · intro hx p hp
    by_cases hd : p ^ gamma f p ∣ q
    · have he : b + (q:ℤ)*m ≡ b [ZMOD (q:ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-m, by ring⟩
      exact (Wq_congr he).mpr hb p hp hd
    · obtain ⟨hpr,hpU⟩ := mem_smallPrimes.mp hp
      exact fun hz => hx p (mem_below.mpr ⟨hpr,by linarith⟩) ⟨⟨hpU,hd⟩,hz⟩
  · rintro hx p hp ⟨⟨hpU,_⟩,hz⟩
    exact hx p (mem_smallPrimes.mpr ⟨(mem_below.mp hp).1,hpU⟩) hz

end Sieve
end GroupIntersective
