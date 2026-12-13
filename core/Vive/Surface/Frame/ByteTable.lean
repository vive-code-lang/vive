-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Views

/-! A byte table lends its row descriptors. Further selectors read
    through the descriptor returned by the first subscript. -/
namespace Vive.Surface.Frame.ByteTable
open Callables (fullWindow octetSequence)

/-- A fresh local can name the table type or infer it from byte rows. -/
def initializer? (calls : Callables) (ty : String) (e : Expr) : Option (List Expr) := do
  let .call {text := "[]", ..} items := e | none
  guard (calls.storageType? ty == some (.slice .bytes))
  return items.toList

/-- A table can borrow a named descriptor directly. Return the
    initializer when a row needs its own descriptor, including a literal. -/
def rowValue? (e : Expr) (ty : Option Core.Ty) : Option Expr := Id.run do
  if let some item := ty.map Core.Ty.referent then
    if octetSequence item then return some (fullWindow e)
    if let .cell inner := item then
      if octetSequence inner then return some (fullWindow (.index e e.site (.literalAt e.site 0)))
  if let .name t := e then
    if !Core.ByteLiterals.quoted t.text then return none
  return some e

/-- Retain the written layout selectors when a subscript yields a
    descriptor. The reader supplies the slot at the operand position. -/
def selectRow? {m} [Monad m] (capture : Expr → m (Option String)) : Expr → m (Option Expr)
  | .field base key => do return (← selectRow? capture base).map (.field · key)
  | .call key ⟨[base,order]⟩ => do
    if key.indexedMethod?.isNone then return none
    return (← selectRow? capture base).map fun row => .call key #[row,order]
  | row@(.index ..) => do return (← capture row).map fun n => .name (row.site.token n)
  | _ => pure none

end Vive.Surface.Frame.ByteTable
