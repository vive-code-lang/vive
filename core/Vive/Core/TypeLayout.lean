-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Object
import Vive.Core.ScopedRecords
import Vive.Source.LayoutQuery

/-! Inline geometry for a type argument. A size or alignment never grants
    permission to materialize, project or reinterpret the corresponding value. -/
namespace Vive.Core.TypeLayout
open ObjectShape (Layout)
open scoped Vive.Analysis.ResultOrder

/-- On the 64-bit target the data pointer, optional occupancy pointer, length
    and capacity each occupy one word. Residents live outside the descriptor. -/
private def descriptor (sparse : Bool) : Layout :=
  let word := (ObjectShape.scalar .word).layout
  let pointers := if sparse then [word,word] else [word]
  Layout.product 1 (pointers ++ [word,word]) id

private abbrev Memo := Std.HashMap Ty Layout

/-- Cache the geometry of each product instantiation in the query. A type
    variable stands for a minimal scalar until the concrete frame is checked. -/
private def geometry (records : List Record) (t : Ty) (done : Memo) : Result (Layout × Memo) := do
  if t.isScalar then return ((ObjectShape.scalar t).layout, done)
  match t with
  | .var _ => return ((ObjectShape.scalar .octet).layout, done)
  | .buf _ => return (descriptor false, done)
  | .slots _ => return (descriptor true, done)
  | .array count elem =>
    let (item,done) ← geometry records elem done
    return (Layout.array count item, done)
  | .named name args =>
    if let some prev := done[t]? then return (prev,done)
    let some r := records.find? (·.name == name) | throw s!"unknown record '{name}'"
    if r.isHostOwned || r.isHostView || r.isScoped || r.isResource || !r.cases.isEmpty || !r.vtable.isEmpty then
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
  let (l,_) ← geometry records t {}
  let n := if query == .size then l.size else l.alignment
  unless n < UInt64.size do throw s!"{query.op} of '{t.spelling}' exceeds a word"
  return n.toUInt64

end Vive.Core.TypeLayout
