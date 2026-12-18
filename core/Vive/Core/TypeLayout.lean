-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ObjectQueries
import Vive.Source.LayoutQuery
import Vive.IEEE.Bits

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
  | .var _ =>
    let l := (ObjectShape.scalar .octet).layout
    return (l,done.insert t l)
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

/-- Expose a measured size or alignment when the selected storage is
    inline. A variable's representative is never a concrete answer. -/
def observed? (records : List Record) (selected : String → Bool) (ty : Ty)
    (query : Source.LayoutQuery) : Option Nat := do
  guard (query matches .size | .align)
  let (layout,used) ← (geometry records ty {}).toOption
  let mut found := false
  for (item,_) in used do
    match item with
    | .var _ => failure
    | .named name _ => found := found || selected name
    | _ => pure ()
  guard found
  return if query == .size then layout.size else layout.alignment

/-- A layout query sees only the parameters stored inline. A buffer or
    reference contributes its descriptor without visiting the referent. -/
def parameters? (records : List Record) (r : Record) : Option (List String) := do
  guard (inlineProduct r)
  let ty := Ty.named r.name (r.params.map .var)
  let (_,layouts) ← (geometry (r :: records) ty {}).toOption
  return r.params.filter fun p => layouts.contains (.var p)

/-- A nominal interval has no declared bit width, regardless of its storage. -/
def encodingWidth? : Ty → Option Nat
  | .integer (.interval ..) => none
  | .fp p => some p.width
  | ty => ty.intDomain?.map (·.rep.bits)

/-- Shared by lexical constants and the selected type of a generic query. -/
def numeric? (ty : Ty) : Source.LayoutQuery → Option Nat
  | .width => encodingWidth? ty
  | .bitMask => (encodingWidth? ty).map fun w => 2 ^ w - 1
  | .msbMask => (encodingWidth? ty).map fun w => 2 ^ (w - 1)
  | .signed => ty.intDomain?.map fun d => if d.rep.signed then 1 else 0
  | .fractionBits => if let .fp p := ty then some p.fractionBits else none
  | .exponentBits => if let .fp p := ty then some p.exponentBits else none
  | .bias => if let .fp p := ty then some p.bias.toNat else none
  | _ => none

def measure (records : List Record) (t : Ty) (query : Vive.Source.LayoutQuery) : Result UInt64 := do
  if query == .plain then
    return if (← ObjectShape.allBitsValid records t) then 1 else 0
  let n ← if query matches .size | .align then do
      let (l,_) ← geometry records t {}
      pure (if query == .size then l.size else l.alignment)
    else do
      let representative := if t matches .var _ then
          if query matches .fractionBits | .exponentBits | .bias then .fp .binary32 else .octet
        else t
      let some value := numeric? representative query
        | throw s!"{query.op} is undefined for '{t.spelling}'"
      pure value
  unless n < UInt64.size do throw s!"{query.op} of '{t.spelling}' exceeds a word"
  return n.toUInt64

end Vive.Core.TypeLayout
