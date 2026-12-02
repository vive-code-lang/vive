-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.StoredTypes

namespace Vive.Core.StorageAllocator

/-- A backing block belongs to its immediate resident type. A containing
    record or inline array can inherit alignment without inheriting a pool. -/
def select (records : List Record) (types : List Ty) : List (Record × StorageAllocator) := Id.run do
  if !records.any (·.allocator.isSome) then return []
  let residents := Std.HashSet.ofList (types.filterMap fun
    | .destinations (.named n _) | .cell (.named n _) | .buf (.named n _) | .slots (.named n _) | .compact (.named n _) => some n
    | _ => none)
  return records.filterMap fun r => do
    let a ← r.allocator
    guard (residents.contains r.name)
    return (r, a)

/-- Compute host authority over the same resident types as native layout.
    Follow instantiated fields, including hidden and recursive storage. A
    phantom argument has no storage edges of its own. -/
def required? (records : List Record) : Option (List Ty → Result (List (Record × StorageAllocator))) := do
  let providers := records.filter (·.allocator.isSome)
  guard (!providers.isEmpty)
  let byName := Std.HashMap.ofList (records.map fun r => (r.name, r))
  return fun roots => return select providers (← Ty.storedTypes byName roots)

end Vive.Core.StorageAllocator
