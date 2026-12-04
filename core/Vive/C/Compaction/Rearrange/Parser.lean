-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Exchange
import Vive.C.Compaction.Parser

/-! Read the guard, both indexed lvalues and each temporary. Repeated
uses of a subobject must name the same element type, index and field. -/
namespace Vive.C.Compaction.Rearrange
open Scalar (Tokens Place)
open Scalar.Header (consume)

structure Resident where
  element : String
  object : Place
  index : Place
  path : Path
  deriving DecidableEq

private def root (ts : Tokens) : Option (Resident × Tokens) := do
  let .name elem :: ts ← consume "((" ts | none
  let (.field obj "data",ts) ← place (← consume "*)" ts) | none
  let (slot,ts) ← place (← consume ")[" ts)
  return (⟨elem,obj,slot,[]⟩,← consume "]" ts)

private def fieldAt : Tokens → Option (Resident × Tokens)
  | .symbol "(" :: ts => do
    if let some result := root (.symbol "(" :: ts) then return result
    let (r,ts) ← fieldAt ts
    let .name id :: ts ← consume ")." ts | none
    return ({r with path := r.path++[id]},ts)
  | _ => none

private def part (obj i j : Place) (ts : Tokens) : Option (String × Leaf × Tokens) := do
  let .name ty :: ts ← consume "{" ts | none
  let (pointer,ts) := match ts with | .symbol "*" :: ts => (true,ts) | _ => (false,ts)
  let (left,ts) ← fieldAt (← consume "old =" ts)
  let (stored,ts) ← fieldAt (← consume ";" ts)
  let (right,ts) ← fieldAt (← consume "=" ts)
  let (restored,ts) ← fieldAt (← consume ";" ts)
  guard (left.object = obj ∧ left.index = i ∧ left = stored ∧ right = restored ∧ right = {left with index := j})
  return (left.element,⟨left.path,ty,pointer⟩,← consume "= old; }" ts)

private def parts (obj i j : Place) (e : String) : Nat → Tokens → Option (List Leaf × Tokens)
  | 0,_ => none
  | n+1,ts => do
    let some (name,leaf,tail) := part obj i j ts | return ([],ts)
    guard (name = e)
    let (leaves,rest) ← parts obj i j e n tail
    return (leaf::leaves,rest)

structure Swap where
  object : Place
  left : Place
  right : Place
  exchange : Exchange
  deriving DecidableEq, Repr

private def bound (ts : Tokens) : Option (Place × Place × Tokens) := do
  let (i,ts) ← place ts
  let (.field obj "len",ts) ← place (← consume "<" ts) | none
  return (obj,i,ts)

private def bounds (ts : Tokens) : Option (Place × Place × Place × Tokens) := do
  let (obj,i,ts) ← bound (← consume "if (!(" ts)
  let (other,j,ts) ← bound (← consume "&&" ts)
  guard (obj = other)
  return (obj,i,j,← consume "))" ts)

private def body (obj i j : Place) (ts : Tokens) : Option (Swap × Tokens) := do
  let (e,x,ts) ← part obj i j ts
  let (xs,rest) ← parts obj i j e ts.length ts
  return (⟨obj,i,j,⟨e,x::xs⟩⟩,rest)

def readSwap (ts : Tokens) : Option (Swap × String × String × Tokens) := do
  let (obj,i,j,ts) ← bounds ts
  let (no,ts) ← jump ts
  let (exchange,rest) ← body obj i j ts
  let (yes,ts) ← jump rest
  return (exchange,yes,no,ts)

end Vive.C.Compaction.Rearrange
