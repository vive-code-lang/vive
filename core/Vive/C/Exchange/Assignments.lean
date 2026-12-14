-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Parser.Block
import Vive.C.Exchange.Syntax
import Vive.C.Reader

/-! Read typed cell lvalues before ordinary places, keeping the scalar
index expression and each projection from the cell. -/
namespace Vive.C.Exchange.Parser
open Scalar (Tokens)
open Read (skip after equal load)

private def cell : Read Home := do
  let ty ← after "((" Read.named
  let .field obj "data" ← after "*)" load | failure
  let i ← Read.arg ")["
  skip "]"
  return .cell ty obj i

private def fields (h : Home) : Tokens → Home × Tokens
  | .symbol "." :: .name label :: ts => fields (h.extend [label]) ts
  | ts => (h,ts)

def home : Tokens → Option (Home × Tokens)
  | .symbol "(" :: ts => do
    let raw := .symbol "(" :: ts
    if let some (obj,tail) := cell raw then return fields obj tail
    if let some (var,tail) := load raw then return fields (.var var) tail
    let (parent,ts) ← home ts
    return fields parent (← Scalar.Header.consume ")" ts)
  | ts => do
    let (var,ts) ← load ts
    return fields (.var var) ts

private def typeName : Tokens → Option (String × Tokens)
  | .name "unsigned" :: .name "char" :: ts => some ("unsigned char",ts)
  | .name "const" :: .name n :: ts => some ("const " ++ n,ts)
  | .name n :: ts => some (n,ts)
  | _ => none

private def temp : Read (String × Bool) := do
  let t ← after "{" typeName
  let ptr ← Read.accept "*"
  skip "old ="
  return (t,ptr)

private def saved (owner : Bool) : Read Home := do
  let old ← home
  if owner then equal (after "; old.data =" home) (old.extend ["data"])
  equal (after ";" home) old
  skip "="
  return old

def part : Read Assignment := do
  let (ty,ptr) ← temp
  let left ← saved (ty == "vv_owner" && !ptr)
  let right ← home
  equal (after ";" home) right
  skip "= old; }"
  return ⟨ty,ptr,left,right⟩

/-- Recover the declared leaves of a whole product exchange. -/
def product (types : Resources.Types) : Read Body := do
  let (ty,false) ← temp | failure
  let some shape := types.lookup ty | failure
  guard (shape matches .product _ | .object _)
  let old ← home
  let .cell elem .. := old.root | failure
  guard (ty == elem && old.path.isEmpty)
  let (dst,src) ← after ";" (C.Storage.Parser.snapshot ty home home)
  guard (old == dst)
  equal home src
  skip "= old; }"
  let fields ← liftM (Compaction.Rearrange.fields types (types.length+1) ty [])
  return .single (fields.map (assignment dst src))

def parts := Read.many part

end Vive.C.Exchange.Parser
