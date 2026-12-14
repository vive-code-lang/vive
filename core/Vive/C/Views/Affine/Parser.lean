-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Test
import Vive.C.Views.Affine.Column

/-! Packed and ordinary byte instructions have the same grammar
    as their labeled counterparts. Each generated local jump
    reaches the marker immediately following it. -/
namespace Vive.C.Views.Affine.Parser
private def marker (id : String) : Read Unit := do
  guard (id.startsWith "aff_next_" && (← Read.named) == id)
  Read.skip ":;"

private def transfer : Read (String × Action) := do
  if let some t ← optional Packed.parse then return (t.success,.packed t)
  if let some (test,t) ← optional (Transfer.parseWith Prod.mk) then return (t.success,.byte test t)
  let s ← Call.Parser.call
  return (s.yes,.call s)

def action : Read Action := do
  if let some (name,op) ← optional transfer then
    marker name
    return op
  let (p,e) ← Column.assignment
  if let some name ← optional Scalar.Parser.jump then marker name
  return .assign p e

def actions : Read (List Action) := fun ts => go (.length ts) ts
where
  go : Fuel → Read (List Action)
    | .done => failure
    | .more next => do
      if ← Read.accept "}" then return []
      if let some name ← optional Scalar.Parser.jump then
        marker name
        return ← go (next ())
      return (← action) :: (← go (next ()))

def parse : Read Loop := do
  let (n,test,idx) ← Column.start
  let some count := limit n | failure
  let some g := tests count test | failure
  guard (g.cursor == idx)
  let ops ← actions
  let (exit,fallback) ← Column.finish idx
  return ⟨g,ops,exit,fallback⟩

end Vive.C.Views.Affine.Parser
