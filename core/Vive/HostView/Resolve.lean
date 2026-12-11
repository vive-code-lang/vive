-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Operands
import Vive.Core.IR.FieldLookup

namespace Vive.HostView

open Core Core.Check

/-- Resolve host accessors in the ordinary procedure slot and record scope. -/
def field (p : Program) (d : OperandScope) (out src path : String) : Result Op := do
  let [name,member] := path.splitOn "." | throw "field needs Type.member"
  let r ← findRecord p name
  unless r.isHostView do throw s!"'{name}' has no host accessors"
  let some (index,ty) := r.fieldType? [] member | throw s!"unknown field '{path}'"
  return .field (← d.typed out ty) (← d.typed src (.host (.record name))) name member index

def slice (d : OperandScope) (name : String) : Result (Nat × Element) := do
  let i ← d.index name
  let .host (.slice elem) := (d.slot i).ty | throw s!"'{name}' is not a host slice"
  return (i,elem)

end Vive.HostView
