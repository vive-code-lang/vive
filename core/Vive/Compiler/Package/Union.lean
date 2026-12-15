-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
import Vive.Core.Result

namespace Vive.Compiler.Package
open Core

/-- A repeated declaration updates its original position.
    Check each key before looking up its predecessor. -/
@[inline] def unionWith (items : List α) (key : α → Result String)
    (merge : α → α → Result α) : Result (List α) := do
  let mut index : Std.HashMap String Nat := {}
  let mut out := #[]
  for x in items do
    let n ← key x
    if let some i := index[n]? then out ← out.modifyM i (merge · x)
    else
      index := index.insert n out.size
      out := out.push x
  return out.toList

/-- Repeated paths must supply the same projected value. -/
def unionBy [BEq β] (items : List α) (name : α → String) (value : α → β) :=
  unionWith items (.ok ∘ name) fun old x =>
    if value old == value x then .ok old else .error s!"conflicting package declaration '{name x}'"

end Vive.Compiler.Package
