-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ObjectValidity
import Vive.Core.ScopedRecords
import Vive.Source.LayoutQuery

/-! Representation queries on a type argument. Their results never grant
    permission to materialize, project or reinterpret the corresponding value. -/
namespace Vive.Core.TypeLayout
open ObjectShape (Layout)
open scoped Vive.Analysis.ResultOrder

/-- Pointers and size fields each occupy one word on the 64-bit target.
    Referenced storage contributes no bytes to the descriptor. -/
private def descriptor (words : Nat) : Layout :=
  Layout.array words (ObjectShape.scalar .word).layout

/-- These records have an inline representation made from their declared fields. -/
def inlineProduct (r : Record) : Bool :=
  !(r.isHostOwned || r.isHostView || r.isScoped || r.isResource || !r.cases.isEmpty || !r.vtable.isEmpty)

private abbrev Memo := Std.HashMap Ty Layout

/-- Cache the geometry of each product instantiation in the query. A type
    variable stands for a minimal scalar until the concrete frame is checked. -/
private def geometry (records : List Record) (t : Ty) (done : Memo) : Result (Layout × Memo) := do
  if t.isScalar then return ((ObjectShape.scalar t).layout, done)
  match t with
  | .var _ => return ((ObjectShape.scalar .octet).layout, done)
  | .ref _ => return (descriptor 1, done)
  | .span | .bytes | .mutbytes | .packedBytes .. | .slice _ | .view .. => return (descriptor 2, done)
  | .buf _ => return (descriptor 3, done)
  | .slots _ => return (descriptor 4, done)
  | .array count elem =>
    let (item,done) ← geometry records elem done
    return (Layout.array count item, done)
  | .named name args =>
    if let some prev := done[t]? then return (prev,done)
    let some r := findDecl? records Record.name name | throw s!"unknown record '{name}'"
    unless inlineProduct r do
      throw s!"'{t.spelling}' has no supported inline layout"
    let mut memo := done
    let mut fields := []
    for field in r.fieldsAt args do
      let (l,next) ← geometry records field.ty memo
      fields := l :: fields
      memo := next
    let l := Layout.product (r.alignment.getD 1) fields.reverse id
    return (l,memo.insert t l)
  | _ => throw s!"'{t.spelling}' has no supported inline layout"
partial_fixpoint

def measure (records : List Record) (t : Ty) (query : Vive.Source.LayoutQuery) : Result UInt64 := do
  if query == .plain then
    return if (← ObjectShape.allBitsValid records t) then 1 else 0
  let (l,_) ← geometry records t {}
  let n := if query == .size then l.size else l.alignment
  unless n < UInt64.size do throw s!"{query.op} of '{t.spelling}' exceeds a word"
  return n.toUInt64

end Vive.Core.TypeLayout
