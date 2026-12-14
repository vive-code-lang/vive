-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Operands

/-! Stage a window coordinate before later edits and retain its
    source expression, original read and selected copy. -/
namespace Vive.Compiler.Correspondence.Framed.Windows
open Surface.Frame (ScalarRead)
open Surface (Expr)
structure Bound where
  value : Expr
  later : Bool

structure Saved where
  slots : Std.HashMap (String × Nat) (String × String) := {}
  reads : Array ScalarRead := #[]

private def cutPlace? (s : PlaceScope) (e : Expr) : Option String := do
  let .name n := e.windowEnd?.getD e | none
  let key := s.names.place n.text
  guard (s.types[key]?.any s.shapes.fixedInteger)
  return key

/-- Endpoint windows stay ordered and representable even in wrapping scopes. -/
private def intervalLimit (e : Expr) (first stop : String) (endpoint : Bool) : Read String := do
  let inclusive := e.inclusiveEnd
  if let (some a,some z) := (first.toNat?,stop.toNat?) then
    let end_ := z + inclusive.toNat
    if a ≤ z && end_ < UInt64.size then return toString (if endpoint then end_ else end_ - a)
  let site := e.site
  if first != "0" then effect site "le" [first,stop] .propagate
  let end_ ← if inclusive then do
      effect site "lt" [stop,toString (UInt64.size - 1)] .propagate
      arithmetic (site.token "+%") stop "1" none
    else pure stop
  if endpoint || first == "0" then return end_
  arithmetic (site.token "-%") end_ first none

def Bound.evaluate (b : Bound) (reading : Read String) (saved : Saved) (startAt := "0") (endpoint := false) : Read ({c : Coordinate // c.expr = b.value} × Saved) := do
  let site := b.value.site
  let state ← get
  let scope := PlaceScope.mk state.scope.names state.types (← read).source.environment.shapes
  let first ← checkpoint site
  let key := cutPlace? scope b.value
  let prior := key.bind fun x => saved.slots[(x,1)]?
  let value ← prior.elim reading fun (v,_) => pure v
  let src ← if b.value.windowEnd?.isSome then intervalLimit b.value startAt value endpoint
    else pure value
  let ready ← checkpoint site
  let cache := if mayWrite b.value then {} else
    key.elim saved.slots fun x => saved.slots.insert (x,1) (value,ready)
  let start := (← get).program.commands.size
  let copy := b.later && src.toNat?.isNone
  if copy then
    if let some (prior,at_) := cache[(src,1)]? then
      return (⟨⟨b.value,scope,src,prior,first,ready,at_⟩,rfl⟩,saved)
  let dst ← if copy then do
      let tmp ← temporary
      effect site "set" [tmp, src]
      pure tmp
    else pure src
  let seen := saved.reads.push {place := src, saved := dst, start}
  let slots := if copy then cache.insert (src,1) (dst,ready) else cache
  return (⟨⟨b.value,scope,src,dst,first,ready,ready⟩,rfl⟩,⟨slots,seen⟩)

/-- Evaluate both element coordinates before either checked byte product.
    The optional prior product belongs to the instant we read its cut. -/
def Coordinate.scale (c : Coordinate) (stride : Nat) (known : Option (String × String))
    (saved : Saved) : Read (Coordinate × Saved) := do
  let site := c.expr.site
  let start ← checkpoint site
  let expr := byteCount stride c.expr
  if let some (value,ready) := known then
    return (⟨expr,c.scope,value,value,start,start,ready⟩,saved)
  let value ← byteOffset site c.saved stride
  let ready ← checkpoint site
  let slots := if c.saved.toNat?.isSome then saved.slots else saved.slots.insert (c.saved,stride) (value,ready)
  return (⟨expr,c.scope,value,value,start,ready,ready⟩,{saved with slots})

/-- Expressions and explicit invocations share the original cut and both
    checked conversions. Capture the first product before a possible edit. -/
def readCut (first count : Bound) (begin_ limit : Read String) (stride : Nat) (saved : Saved) (endpoint := false) :
    Read ({cut : Cut // cut.start.expr = first.value ∧ cut.count.expr = count.value} × Saved) := do
  let (a,saved) ← first.evaluate begin_ saved
  let start := if stride == 1 then none else saved.slots[(a.val.saved,stride)]?
  let (b,saved) ← count.evaluate limit saved a.val.saved endpoint
  let cut := fun bytes => Subtype.mk (Cut.mk a.val b.val bytes) ⟨a.property,b.property⟩
  if stride == 1 then return (cut none,saved)
  let count := saved.slots[(b.val.saved,stride)]?
  let (offset,saved) ← a.val.scale stride start saved
  let (length,saved) ← b.val.scale stride count saved
  return (cut (some (offset,length)),saved)

end Vive.Compiler.Correspondence.Framed.Windows
