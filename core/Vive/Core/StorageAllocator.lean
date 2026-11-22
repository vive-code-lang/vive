-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.StoredTypes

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
  let types := Ty.storedTypes records
  fun roots => return select providers (← types roots)

end Vive.Core.StorageAllocator
