-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Query

namespace Vive.Surface.Authoring
open Lean

/-- Render selected bodies and the signatures of their direct callees. -/
def CheckedFrames.describe (frames : CheckedFrames) (moduleName : String) (q : ContextQuery) :
    Except String Json := do
  let q := q.resolve frames.selector
  let lookup := fun name => do
    let some f := frames.members[name]? | throw s!"E_ENTRY: procedure does not exist: {name}"
    return f
  let bodies ← q.select lookup (·.calls.toList)
  let boundaries := [("core_admission", Json.str "checked"), ("calls", Json.str "direct checked targets")]
  unless q.structured do return q.description moduleName boundaries
  let mut selected := bodies
  for name in bodies do
    selected := selected.insertMany (← lookup name).calls
  let mut rows := []
  let mut families : Std.HashMap String Json := {}
  for name in selected do
    let rendered ← (← lookup name).render (bodies.contains name)
    if let some (key,family) := rendered.family? then
      unless families.contains key do families := families.insert key family.get
    rows := (name,rendered.row)::rows
  let mut callers := #[]
  for (name,f) in frames.members do
    if f.calls.contains q.entry then callers := callers.push name
  let mut fields := [("functions",Json.mkObj rows),("callers",toJson callers.qsort),
    ("omitted_functions",toJson (frames.members.size-selected.size))]
  let domains := frames.domains selected
  unless domains.isEmpty do fields := ("domains",Json.mkObj domains)::fields
  unless families.isEmpty do fields := ("families",Json.mkObj families.toList)::fields
  return q.description moduleName boundaries fields

end Vive.Surface.Authoring
