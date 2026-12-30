import Early.Ramsey62Choices
import Early.Ramsey62Reduced

/-! A pullback assigns colors to edges between the two templates.
This is the simultaneous overlap test of FKR, §5. In the remaining cases
we use Kramer's global argument. -/

namespace Early.Ramsey.FKR.Code

structure Edge where
  a : P
  b : P
  d : C

abbrev Edges := List Edge

def cells (m : Layout) (t u : Bool) (r : P × P) (j : D) :=
  (List.finRange 5).flatMap fun k : K =>
    if m.any (fun z => z.1 == ringPos t r.1 j k) then [] else
      (List.finRange 5).filterMap fun l : K =>
        if m.any (fun z => z.2 == ringPos u r.2 j l) then none else some (k,l)

def pull (t u : Bool) (m : Layout) (r : P × P) (j : D) (w : ℕ) : Edges :=
  (cells m t u r j).filterMap fun z =>
    let v := pixel w z.1 z.2
    if v = 3 then none else
      some ⟨ringPos t r.1 j z.1,ringPos u r.2 j z.2,shade j v⟩

def options (t u : Bool) (m : Layout) (r : P × P) (j : D) : List Edges :=
  (choices t u m r j).map fun n => pull t u m r j (readWord n)

def agree (t u : Bool) (e f : Edge) : Bool :=
  if e.a = f.a then
    if e.b = f.b then e.d == f.d else
      e.d != f.d || e.d != (table u e.b f.b).castSucc
  else if e.b = f.b then e.d != f.d || e.d != (table t e.a f.a).castSucc else true

def compatible (t u : Bool) (e f : Edges) := e.all fun a => f.all (agree t u a)

def combine (e f : List Edges) : List Edges :=
  e.flatMap fun a => f.map (fun b => a ++ b)

def row (t u : Bool) (m : Layout) (r : P × P) : List Edges :=
  let z := options t u m r
  combine (z 0) (z 1) ++ combine (z 0) (z 2) ++ combine (z 1) (z 2)

def search (t u : Bool) (m : Layout) : Layout → Edges → Bool
  | [], _ => true
  | r::rs, es => (row t u m r).any fun a =>
      compatible t u a es && search t u m rs (a ++ es)

def admits (t u : Bool) (m : Layout) (es : Edges) (r : P × P) :=
  let test := fun j => (options t u m r j).any (compatible t u es)
  (test 0 && test 1) || (test 0 && test 2) || (test 1 && test 2)

def forceLow (t u : Bool) (m : Layout) (r : P × P) : Bool :=
  (options t u m r 2).all fun es => !(m.all (admits t u m es))

def survives (t u : Bool) (m : Layout) : Bool :=
  decide (m.map Prod.fst = [13,10,2,1,0]) &&
    m.all fun r =>
      ((choices t u m r 0).all isT && (choices t u m r 1).all isT) && forceLow t u m r

/-- The witness is a short list of vertices already obstructing simultaneous
extension. A blank list marks a retained matching. -/
def check (t u : Bool) (m guide : Layout) :=
  if guide.isEmpty then survives t u m
  else (guide.all fun r => decide (r ∈ m)) && !(search t u m guide [])

end Early.Ramsey.FKR.Code
