module
public import LottSimdCore
public meta import Lean.Elab.Term

/-! Compact notation for a block of witnesses. This elaborator constructs
a term using only existential introduction and reflexivity. The kernel
checks the verification equation by definitional equality. -/
public meta section
open Lean
namespace Lott.Packed.Simd

private partial def readTree : List String → Option (Expr × List String)
  | [] => none
  | x :: xs => do
    if x.startsWith "b" then
      let v ← (x.drop 1).toString.toNat?
      let (l,xs) ← readTree xs
      let (r,xs) ← readTree xs
      return (mkApp3 (mkConst ``Tree.node) (mkRawNatLit v) l r,xs)
    else
      let n ← x.toNat?
      return (mkApp (mkConst ``Tree.leaf) (mkRawNatLit n),xs)

private def fromNS (s : String) : Nat := Id.run do
  let mut val := 0
  for n in s.splitOn "/" do val := (val <<< 512) + n.toNat!
  return val

open Lean Elab Term in
elab "rows% " args:str tree:str : term <= goal => do
  let some (e,[]) := readTree (tree.getString.splitOn " ") | throwError "Malformed tree"
  let vals := (args.getString.splitOn " ").map (fun s => mkRawNatLit (fromNS s))
  unless vals.length == 5 do throwError "Expected five planes"
  let batch := mkAppN (Lean.mkConst ``Batch.mk) vals.toArray
  let mut ty ← instantiateMVars goal
  let mut steps := #[]
  for x in [batch,e] do
    ty ← Meta.whnf ty
    let .app (.app _ t) p := ty | throwError "expected existential"
    steps := steps.push (mkApp3 (Lean.mkConst ``Exists.intro [Level.one]) t p x)
    ty := p.beta #[x]
  let mut pf := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)
  for e in steps.reverse do pf := mkApp e pf
  return pf

end Lott.Packed.Simd
