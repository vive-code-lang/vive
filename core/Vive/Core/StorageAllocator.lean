-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Core.IR.Declarations

namespace Vive.Core.StorageAllocator

/-- A backing block belongs to its immediate resident type. A containing
    record or inline array can inherit alignment without inheriting a pool. -/
def select (records : List Record) (types : List Ty) : List (Record × StorageAllocator) := Id.run do
  if !records.any (·.allocator.isSome) then return []
  let residents := Std.HashSet.ofList (types.filterMap fun
    | .buf (.named n _) | .slots (.named n _) | .compact (.named n _) => some n
    | _ => none)
  return records.filterMap fun r => do
    let a ← r.allocator
    guard (residents.contains r.name)
    return (r, a)

/-- Compute host authority over the same resident types as native layout.
    Follow instantiated fields, including hidden and recursive storage. A
    phantom argument has no storage edges of its own. -/
def required (records : List Record) : List Ty → Result (List (Record × StorageAllocator)) :=
  let providers := records.filter (·.allocator.isSome)
  if providers.isEmpty then fun _ => pure [] else
  let byName := Std.HashMap.ofList (records.map fun r => (r.name, r))
  let children : Ty → Result (List Ty)
    | .named n args => return (byName[n]?).toList.flatMap fun r => (r.fieldsAt args).map (·.ty)
    | .array _ e | .buf e | .slots e | .compact e | .ref e | .slice e | .view _ e => return [e]
    | _ => return []
  fun roots => return select providers (← Analysis.Reachable.reachableFromRoots roots children)

end Vive.Core.StorageAllocator
