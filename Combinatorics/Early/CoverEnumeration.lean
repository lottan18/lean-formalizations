import Early.CoverMinimum

/-! Final residue search of §3. Divisibility containment is excluded
in either direction, since the moduli chosen first for normalization
need not be the smallest ones. The remaining class sizes give an early
exit whenever there are too many uncovered residues. -/
namespace Early.Cover

abbrev Code := List Class

def containsClass (c d : Class) : Bool := decide (c.2 ∣ d.2) && (d.1 % c.2 == c.1)

def compatible (L : Code) (c : Class) :=
  L.all fun d => !(containsClass c d || containsClass d c)

def remaining (M : ℕ) (ms : List ℕ) := (ms.map (fun m => M/m)).sum

def openRows (M : ℕ) (L : Code) :=
  (List.range M).filter fun x => L.all (fun c => x % c.2 != c.1)

def enumerate (M : ℕ) (G : List Code) : List ℕ → Code → List ℕ → Bool
  | [], L, I => !I.isEmpty || G.contains L
  | m::ms, L, I =>
    if remaining M (m::ms) < I.length then true
    else (List.range m).all fun r =>
      if compatible L (r,m)
      then enumerate M G ms ((r,m)::L) (I.filter fun x => x%m != r)
      else true

def given : Code := [(1,3),(0,9),(0,16)]
def pending : List ℕ := [4,6,8,12,18,24,48,36]

def normalized (r₁₂ r₁₈ r₂₄ r₃₆ r₄₈ : ℕ) : Code :=
  [(r₃₆,36),(r₄₈,48),(r₂₄,24),(r₁₈,18),(r₁₂,12),(4,8),(5,6),(2,4)] ++ given

def A₁ := normalized 3 3 0 33 8
def A₂ := normalized 3 3 8 33 24
def A₃ := normalized 3 15 0 21 8
def A₄ := normalized 3 15 8 21 24
def B₁ := normalized 9 3 0 15 8
def B₂ := normalized 9 3 8 15 24
def B₃ := normalized 9 15 0 3 8
def B₄ := normalized 9 15 8 3 24

def four : List Code := [A₁,A₂,A₃,A₄]
def eight : List Code := four ++ [B₁,B₂,B₃,B₄]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem enumerate_eight : enumerate 144 eight pending given (openRows 144 given) := by
  decide +kernel

end Early.Cover
