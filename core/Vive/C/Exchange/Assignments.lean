-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Parser.Block
import Vive.C.Exchange.Syntax
import Vive.C.Compaction.Parser

/-! Read typed cell lvalues before ordinary places, keeping the scalar
index expression and each projection from the cell. -/
namespace Vive.C.Exchange.Parser
open Scalar (Tokens)
open Scalar.Header (consume)
open Compaction (place)
private def expr := Scalar.Parser.expression {}

private def cell (ts : Tokens) : Option (Home × Tokens) := do
  let .name ty :: ts ← consume "((" ts | none
  let (.field obj "data",ts) ← place (← consume "*)" ts) | none
  let (i,ts) ← expr (← consume ")[" ts)
  return (.cell ty obj i,← consume "]" ts)

private def fields (h : Home) : Tokens → Home × Tokens
  | .symbol "." :: .name label :: ts => fields (h.extend [label]) ts
  | ts => (h,ts)

def home : Tokens → Option (Home × Tokens)
  | .symbol "(" :: ts => do
    let raw := .symbol "(" :: ts
    if let some (obj,tail) := cell raw then return fields obj tail
    if let some (var,tail) := place raw then return fields (.var var) tail
    let (parent,ts) ← home ts
    return fields parent (← consume ")" ts)
  | ts => do
    let (var,ts) ← place ts
    return fields (.var var) ts

private def typeName : Tokens → Option (String × Tokens)
  | .name "unsigned" :: .name "char" :: ts => some ("unsigned char",ts)
  | .name "const" :: .name n :: ts => some ("const " ++ n,ts)
  | .name n :: ts => some (n,ts)
  | _ => none

private def temp (ts : Tokens) : Option (String × Bool × Tokens) := do
  let (t,ts) ← typeName (← consume "{" ts)
  let (ptr,ts) := match ts with | .symbol "*" :: ts => (true,ts) | _ => (false,ts)
  return (t,ptr,← consume "old =" ts)

private def saved (owner : Bool) (ts : Tokens) : Option (Home × Tokens) := do
  let (old,ts) ← home ts
  let ts ← if owner then do
    let (data,rest) ← home (← consume "; old.data =" ts)
    guard (data == old.extend ["data"])
    pure rest
  else pure ts
  let (dst,ts) ← home (← consume ";" ts)
  guard (old = dst)
  return (old,← consume "=" ts)

private def placed (ts : Tokens) : Option (Home × Tokens) := do
  let (src,ts) ← home ts
  let (dst,ts) ← home (← consume ";" ts)
  guard (src = dst)
  return (src,← consume "= old; }" ts)

def part (ts : Tokens) : Option (Assignment × Tokens) := do
  let (ty,ptr,ts) ← temp ts
  let (left,ts) ← saved (ty == "vv_owner" && !ptr) ts
  let (right,ts) ← placed ts
  return (⟨ty,ptr,left,right⟩,ts)

/-- The snapshot and displaced value have the cell's product type.
    A whole assignment transfers every declared leaf. Use the declarations
    of this unit to recover the paths for the usual exchange model. -/
def product (types : Resources.Types) (ts : Tokens) : Option (Body × Tokens) := do
  let (ty,false,ts) ← temp ts | none
  let (old,ts) ← home ts
  let .cell elem .. := old.root | none
  guard (ty == elem && old.path.isEmpty)
  let ((dst,src),ts) ← C.Storage.Parser.snapshot ty home home (← consume ";" ts)
  let (other,ts) ← home ts
  guard (old == dst && other == src)
  let ts ← consume "= old; }" ts
  let shape ← types.lookup ty
  guard (shape matches .product _ | .object _)
  let fields ← Compaction.Rearrange.fields types (types.length+1) ty []
  return (.single (fields.map (assignment dst src)),ts)

private def body : Nat → Tokens → Option (List Assignment × Tokens)
  | 0,ts => if ts.isEmpty then some ([],[]) else none
  | fuel+1,ts => do
    let some (p,ts) := part ts | return ([],ts)
    let (ps,tail) ← body fuel ts
    return (p::ps,tail)

def parts (ts : Tokens) := body ts.length ts

end Vive.C.Exchange.Parser
