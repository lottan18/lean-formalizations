import Early.CoverDensity

/-! The necessary condition from the Jenkin–Simpson partition,
applied successively to the classes modulo powers of 2. A row stores
the number of still required odd residue classes in one part. Zero
rows are dropped. Event (0,0) splits every part into two, while (m,v)
allows one class of modulus m to supply v residues in a single part. -/
namespace Early.Cover

abbrev Event := ℕ × ℕ
abbrev Rows := List ℕ

def debit (A : Rows) (t v : ℕ) : Rows :=
  if v < t then (t-v) :: (A.erase t) else A.erase t

inductive Plan : List Event → Rows → List ℕ → Prop where
  | done : Plan [] [] []
  | split {es A C} : Plan es (A ++ A) C → Plan ((0,0)::es) A C
  | skip {es A C m v} : m ≠ 0 → Plan es A C → Plan ((m,v)::es) A C
  | use {es A C m v t} : m ≠ 0 → t ∈ A → Plan es (debit A t v) C →
      Plan ((m,v)::es) A (m::C)

def supply : List Event → ℕ
  | [] => 0
  | (m,v)::es => if m = 0 then supply es / 2 else v + supply es

def check (G : List ℕ) : List Event → Rows → ℕ → Bool → Bool
  | [], A, k, ok => !A.isEmpty || (k == 0 && ok)
  | (m,v)::es, A, k, ok =>
    if k < A.length || supply ((m,v)::es) < A.sum then true
    else if m = 0 then check G es (A ++ A) k ok
    else check G es A k ok &&
      (k == 0 || A.eraseDups.all (fun t =>
        check G es (debit A t v) (k-1) (ok && G.contains m)))

def eleven : List ℕ := [3,4,6,8,9,12,16,18,24,36,48]

def events (u : ℕ) (w : ℕ) (ms : List ℕ) : List Event :=
  ms.map fun m => (m,u/(m/w))

def e432 := events 27 1 [3,9,27] ++ [(0,0)] ++ events 27 2 [6,18,54] ++ [(0,0)] ++
  events 27 4 [4,12,36,108] ++ [(0,0)] ++ events 27 8 [8,24,72,216] ++ [(0,0)] ++
  events 27 16 [16,48,144,432]

end Early.Cover
