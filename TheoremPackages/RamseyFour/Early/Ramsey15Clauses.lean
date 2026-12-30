import Early.RamseyRUPTable
import Early.Ramsey62Basic

/-! The finite exclusion used in extending a three-coloring of K₁₅.
The two color classes of size five about vertex 0 are ordered as
red pentagons. The three other red neighbors of vertex 1 are 5,10,12. -/
open Early.Ramsey.RUP
namespace Early.Ramsey.FKR.Fifteen

abbrev Paint := ℕ → ℕ → D

def red (j : ℕ) : Prop := j = 5 ∨ j = 10 ∨ j = 12
instance (j : ℕ) : Decidable (red j) := by unfold red; infer_instance

def cycleColor (i j other : ℕ) := if j = i+1 ∨ j = i+4 then 0 else other

structure Fixed (c : Paint) : Prop where
  mono : ∀ i j k : ℕ, i < j → j < k → k < 15 →
    c i j = c i k → c i j ≠ c j k
  first : ∀ j, 0 < j → j < 15 → (c 0 j).val = j / 5
  blue : ∀ i j, i < j → j < 5 → (c (5+i) (5+j)).val = cycleColor i j 2
  green : ∀ i j, i < j → j < 5 → (c (10+i) (10+j)).val = cycleColor i j 1
  second : ∀ j, 2 ≤ j → j < 15 → ((c 1 j).val = 0 ↔ red j)

def positive (i j d : ℕ) := 2 * (45*j + 3*i + d)
def lit (i j d : ℕ) := (2:ℕ) ^ positive i j d
def neg (i j d : ℕ) := (2:ℕ) ^ (positive i j d + 1)

def atom (c : Paint) (x : ℕ) := (c (x/3%15) (x/45)).val = x%3
def valid (c : Paint) (x : ℕ) := if x%2 = 0 then atom c (x/2) else ¬ atom c (x/2)

variable {c : Paint}

theorem dual (c : Paint) (i : ℕ) : valid c i → ¬ valid c (opp i) := by
  unfold valid opp
  split
  · rename_i hi
    simp [show (i+1)%2 ≠ 0 by omega,show (i+1)/2=i/2 by omega]
  · rename_i hi
    simp [show (i-1)%2 = 0 by omega,show (i-1)/2=i/2 by omega]

theorem decode (c : Paint) {i d : ℕ} (hi : i < 15) (j : ℕ) (hd : d < 3) :
    atom c (45*j + 3*i + d) ↔ (c i j).val = d := by
  unfold atom
  rw [show (45*j+3*i+d)/3%15 = i by omega,show (45*j+3*i+d)/45 = j by omega,
    show (45*j+3*i+d)%3 = d by omega]

theorem holds_lit {i j d : ℕ} (hi : i < 15) (hd : d < 3)
    (he : (c i j).val = d) : Holds (valid c) (lit i j d) := by
  refine ⟨positive i j d,by simp [lit],?_⟩
  simp [valid,positive,decode c hi j hd,he]

theorem holds_neg {i j d : ℕ} (hi : i < 15) (hd : d < 3)
    (he : (c i j).val ≠ d) : Holds (valid c) (neg i j d) := by
  refine ⟨positive i j d+1,by simp [neg],?_⟩
  have h : (positive i j d+1)/2 = 45*j + 3*i + d := by unfold positive; omega
  rw [valid,if_neg (by unfold positive; omega),h,decode c hi j hd]
  exact he

theorem either {a b : ℕ} (h : Holds (valid c) a ∨ Holds (valid c) b) :
    Holds (valid c) (a ||| b) := by
  rcases h with ⟨i,hi,hp⟩ | ⟨i,hi,hp⟩ <;> exact ⟨i,by simp [hi],hp⟩

def exclusive (i j a b : ℕ) := neg i j a ||| neg i j b
def edge (i j : ℕ) :=
  [lit i j 0 ||| (lit i j 1 ||| lit i j 2), exclusive i j 0 1, exclusive i j 0 2, exclusive i j 1 2]

def triangle (i j k d : ℕ) := neg i j d ||| (neg i k d ||| neg j k d)

theorem holds_excl (c : Paint) {i j a b : ℕ} (hi : i < 15) (ha : a < 3)
    (hb : b < 3) (hn : a ≠ b) : Holds (valid c) (exclusive i j a b) := by
  apply either
  by_cases he : (c i j).val = a
  · exact Or.inr (holds_neg hi hb (he.trans_ne hn))
  exact Or.inl (holds_neg hi ha he)

theorem holds_edge (c : Paint) {i j : ℕ} (hi : i < 15) :
    ∀ a ∈ edge i j, Holds (valid c) a := by
  simp only [edge,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  refine ⟨either ?_,holds_excl c hi (by decide) (by decide) (by decide),
    holds_excl c hi (by decide) (by decide) (by decide),
    holds_excl c hi (by decide) (by decide) (by decide)⟩
  have := (c i j).isLt
  rcases show (c i j).val = 0 ∨ (c i j).val = 1 ∨ (c i j).val = 2 by omega with h|h|h
  · exact Or.inl (holds_lit hi (by decide) h)
  · exact Or.inr (either (Or.inl (holds_lit hi (by decide) h)))
  · exact Or.inr (either (Or.inr (holds_lit hi (by decide) h)))

theorem holds_triangle (hc : Fixed c) {i j k d : ℕ}
    (hi : i < j) (hj : j < k) (hk : k < 15) (hd : d < 3) :
    Holds (valid c) (triangle i j k d) := by
  apply either
  by_cases h : (c i j).val = d
  · right
    apply either
    by_cases h' : (c i k).val = d
    · right
      apply holds_neg (by omega) hd
      intro he
      exact hc.mono i j k hi hj hk (Fin.ext (h.trans h'.symm)) (Fin.ext (h.trans he.symm))
    exact Or.inl (holds_neg (by omega) hd h')
  exact Or.inl (holds_neg (by omega) hd h)

end Early.Ramsey.FKR.Fifteen
