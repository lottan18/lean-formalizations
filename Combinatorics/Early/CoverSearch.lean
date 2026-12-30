import Early.CoverPrimitive
import Early.CoverStage

/-! An independent implementation of the search for Table 1. We use
the support ordering of §3. At each step we retain the affine maps
stabilizing all earlier classes and take the least residue in each
orbit. The paper instead compares complete systems. This changes the
representative but leaves the equivalence relation unchanged.
The binary digits of a natural number store a subset of [0,M). -/
namespace Early.Cover.Table

abbrev Map := ℕ × ℕ

def value (g : Map) (m r : ℕ) := (g.1*r+g.2)%m

def rows : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, w => if w == 0 then [] else w.log2 :: rows k (w-2^w.log2)

def mask (M m r : ℕ) := (2^M-1)/(2^m-1) * 2^r

structure Node where
  prefixRev : Code
  holes : ℕ
  single : ℕ
  P : ℕ
  H : List Map

def start (M : ℕ) : Node :=
  ⟨[],2^M-1,0,1,((List.range M).filter (fun a => a.gcd M == 1)).map (·,0)⟩

def lifts (s : Node) (m : ℕ) :=
  s.H.flatMap fun g => (List.range (s.P.lcm m / s.P)).map fun t => (g.1,g.2+t*s.P)

def allowed (s : Node) (m r : ℕ) : Bool :=
  (lifts s m).all fun g => r ≤ value g m r

def choices (M : ℕ) (s : Node) (m : ℕ) :=
  (((rows M s.holes).map (· % m)).eraseDups).filter (allowed s m)

def step (M : ℕ) (s : Node) (m r : ℕ) : Node :=
  let new := s.holes &&& mask M m r
  ⟨(r,m)::s.prefixRev,s.holes ^^^ new,
   (s.single ^^^ (s.single &&& mask M m r)) ||| new,
   s.P.lcm m,(lifts s m).filter fun g => value g m r == r⟩

def done (M : ℕ) (s : Node) : Bool :=
  s.holes == 0 && s.P == M && s.prefixRev.any (fun c => c.2%2 != 0) &&
    s.prefixRev.all (fun c => s.single &&& mask M c.2 c.1 != 0)

def active (M k : ℕ) (ms : List ℕ) (s : Node) : Bool :=
  (rows M s.holes).length ≤ remaining M (ms.take k)

def extend (M m : ℕ) (ss : List Node) : List Node :=
  ss.flatMap fun s => (choices M s m).map (step M s m)

def search (M : ℕ) : List ℕ → ℕ → List Node → List (List Code)
  | _, 0, ss =>
    let g := (ss.filter (done M)).map Node.prefixRev
    if g.isEmpty then [] else [g]
  | [], _+1, _ => []
  | m::ms, k+1, ss =>
    let us := ss.filter (active M (k+1) (m::ms))
    if us.isEmpty || ms.length < k then []
    else search M ms (k+1) us ++ search M ms k (extend M m us)

def mods (M : ℕ) := (List.range (M+1)).filter fun m => decide (2 ≤ m) && M%m == 0

def table (M k : ℕ) := search M (mods M) k [start M]

def count (gs : List (List Code)) := (gs.length,gs.flatten.length)

end Early.Cover.Table
