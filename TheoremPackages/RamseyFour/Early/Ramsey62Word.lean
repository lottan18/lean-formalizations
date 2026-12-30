import Early.Ramsey62Action

/-! Ordered pentagons and the square array of edges between them.
The value 3 in such an array records equality of the positions. -/

namespace Early.Ramsey.FKR
abbrev K := Fin 5

def edge5 (i j : K) : D := if i+1 = j ∨ j+1 = i then 1 else 2

def Pent (t : Bool) (p : K → P) : Prop :=
  Function.Injective p ∧ ∀ i j, i ≠ j → table t (p i) (p j) = edge5 i j

def pixel (w : ℕ) (i j : K) : C :=
  ⟨(w >>> (2*(5*i.val+j.val))) % 4,Nat.mod_lt _ (by decide)⟩

end Early.Ramsey.FKR
