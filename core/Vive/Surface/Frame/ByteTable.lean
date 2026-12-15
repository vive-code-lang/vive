-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Views

/-! A byte table lends its row descriptors. Further selectors read
    through the descriptor returned by the first subscript. -/
namespace Vive.Surface.Frame.ByteTable
open Callables (fullWindow octetSequence)

/-- A table can borrow a named descriptor directly. Return the
    initializer when a row needs its own descriptor, including a literal. -/
def rowValue? (e : Expr) (ty : Option Core.Ty) : Option Expr := Id.run do
  let needsWindow (t : Core.Ty) := (t matches .view _ .octet) || octetSequence t
  if let some item := ty.map Core.Ty.referent then
    if needsWindow item then return some (fullWindow e)
    if let .cell inner := item then
      if needsWindow inner then return some (fullWindow (.index e e.site (.literalAt e.site 0)))
  if let .name t := e then
    if !Core.ByteLiterals.quoted t.text then return none
  return some e

/-- Retain the written layout selectors when a subscript yields a
    descriptor. The reader supplies the slot at the operand position. -/
def selectRow? {m} [Monad m] (capture : Expr → m (Option String)) : Expr → m (Option Expr) :=
  walk []
where
  walk (steps : List (Expr → Expr)) : Expr → m (Option Expr)
    | .field base key => walk ((.field · key) :: steps) base
    | .call key ⟨[base,order]⟩ =>
      if key.indexedMethod?.isSome then walk ((fun e => .call key #[e,order]) :: steps) base else pure none
    | row@(.index ..) => do
      return (← capture row).map fun n => steps.foldl (fun e step => step e) (.name (row.site.token n))
    | _ => pure none

end Vive.Surface.Frame.ByteTable
