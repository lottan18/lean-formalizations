module
public import LottPackedCore

/-! Process 512 clique covers at a time. Each bit plane has 512 rows of
512 bits. Positions 0 through 299 store shape labels. The unused space
keeps neighboring rows separate when shifting by square differences.
The all-zero label means no clique starts here. -/

@[expose] public section
namespace Lott.Packed.Simd

def stripe (w h : Nat) : Nat → Nat
  | 0 => 2^h-1
  | d+1 =>
    let z := stripe w h d
    Nat.lor z (Nat.shiftLeft z (w*2^d))

def fold (h d x : Nat) : Nat :=
  let m := stripe (2*h) h d
  Nat.land x m + Nat.land (Nat.shiftRight x h) m

def swar (x : Nat) : Nat → Nat
  | 0 => x
  | j+1 => fold (2^j) (17-j) (swar x j)

def field (x p w : Nat) : Nat := Nat.land (Nat.shiftRight x p) (2^w-1)

structure Batch where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def active (z : Batch) := Nat.lor z.a (Nat.lor z.b (Nat.lor z.c (Nat.lor z.d z.e)))

def requireBit (v i x : Nat) : Nat :=
  if v.testBit i then x else Nat.xor x (stripe 512 300 9)

def mark (z : Batch) (v : Nat) : Nat :=
  Nat.land (stripe 512 300 9) (Nat.land (requireBit v 0 z.a)
    (Nat.land (requireBit v 1 z.b) (Nat.land (requireBit v 2 z.c)
      (Nat.land (requireBit v 3 z.d) (requireBit v 4 z.e)))))

def shapes : List (Nat × Nat × Nat) :=
  [(1, 0, 0),
   (2, 1, 1),
   (3, 4, 4),
   (4, 9, 9),
   (5, 16, 16),
   (6, 25, 25),
   (7, 36, 36),
   (8, 49, 49),
   (9, 64, 64),
   (10, 81, 81),
   (11, 100, 100),
   (12, 121, 121),
   (13, 144, 144),
   (14, 169, 169),
   (15, 196, 196),
   (16, 225, 225),
   (17, 256, 256),
   (18, 289, 289),
   (19, 9, 25),
   (20, 16, 25),
   (21, 25, 169),
   (22, 36, 100),
   (23, 64, 100),
   (24, 64, 289),
   (25, 81, 225),
   (26, 144, 169),
   (27, 144, 225),
   (28, 225, 289)]

def restricted (z : Batch) (i v : Nat) : Nat :=
  Nat.land (mark z i) (stripe 512 (if v ≤ 212 then 300 else 212) 9)

def render (z : Batch) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (i,u,v)::t =>
    let m := restricted z i v
    Nat.lor (Nat.lor m (Nat.lor (Nat.shiftLeft m u) (Nat.shiftLeft m v))) (render z t)

def verifyRows (val cost : Nat) (a k : Nat) : Tree → Bool
  | .leaf w =>
    (Nat.ble w 511 && Nat.ble a full) &&
    (Nat.ble (field cost (512*w) 512) k &&
      Nat.beq (Nat.land (Nat.shiftRight val (512*w)) a) a)
  | .node v l r =>
    (Nat.ble 1 k && Nat.ble v 300) &&
    (verifyRows val cost (incl a v) (k-1) l && verifyRows val cost (excl a v) k r)

def check (z : Batch) (a k : Nat) (t : Tree) : Bool :=
  verifyRows (render z shapes) (swar (active z) 9) a k t

def Proved (a k : Nat) : Prop := ∃ z t, check z a k t = true

/-- Split a large certificate into batches. The leaves of this proof
record either a simultaneous check or an ordinary short certificate. -/
inductive Certified : Nat → Nat → Prop where
  | batch {a k : Nat} (h : Proved a k) : Certified a k
  | single {a k : Nat} (h : Valid a k) : Certified a k
  | combine {a k v inc exc : Nat} (hv : v ≤ 300) (hk : 1 ≤ k)
      (hi : incl a v = inc) (he : excl a v = exc)
      (l : Certified inc (k-1)) (r : Certified exc k) : Certified a k

end Lott.Packed.Simd
