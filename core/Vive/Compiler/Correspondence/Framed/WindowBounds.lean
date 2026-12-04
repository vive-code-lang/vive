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
  slots : Std.HashMap String (String × String) := {}
  reads : Array ScalarRead := #[]

def Bound.evaluate (b : Bound) (reading : Read String) (saved : Saved) : Read ({c : Coordinate // c.expr = b.value} × Saved) := do
  let site := b.value.site
  let state ← get
  let scope := PlaceScope.mk state.scope.names state.types (← read).source.environment.shapes
  let first ← checkpoint site
  let src ← reading
  let ready ← checkpoint site
  let cache := if mayWrite b.value then {} else saved.slots
  let start := (← get).program.commands.size
  let copy := b.later && src.toNat?.isNone
  if copy then
    if let some (prior,at_) := cache[src]? then
      return (⟨⟨b.value,scope,src,prior,first,ready,at_⟩,rfl⟩,saved)
  let dst ← if copy then do
      let tmp ← temporary
      effect site "set" [tmp, src]
      pure tmp
    else pure src
  let seen := saved.reads.push {place := src, saved := dst, start}
  let slots := if copy then cache.insert src (dst,ready) else cache
  return (⟨⟨b.value,scope,src,dst,first,ready,ready⟩,rfl⟩,⟨slots,seen⟩)

end Vive.Compiler.Correspondence.Framed.Windows
