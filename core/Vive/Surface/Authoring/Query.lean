-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Analysis.Reachable.Fold

namespace Vive.Surface.Authoring
open Lean

structure FrameDescription where
  row : Json
  family? : Option (String × Thunk Json) := none

/-- Keep frame rendering behind the same selection boundary as value bodies. -/
structure FrameMember where
  calls : Array String
  render : Bool → Except String FrameDescription

structure CheckedFrames where
  members : Std.HashMap String FrameMember
  selector : String → String
  types : (selected bodies : Std.HashSet String) → List (String × Json)

/-- Auto requests both views. Source alone still checks every selector. -/
structure ContextQuery where
  entry : String
  expand : Array String
  dependencies : Bool
  structured : Bool
  fullSource : Bool

namespace ContextQuery

def resolve (q : ContextQuery) (selector : String → String) : ContextQuery :=
  {q with entry := selector q.entry, expand := q.expand.map selector}

/-- Check each root once. Only the structured view needs a closure of selected bodies. -/
def select (q : ContextQuery) (lookup : String → Except String α)
    (calls : α → List String) : Except String (Std.HashSet String) := do
  let targets := fun name => do
    let member ← lookup name
    return if q.structured && q.dependencies then calls member else []
  let found ← Analysis.Reachable.foldFromRoots (q.entry :: q.expand.toList) id targets (fun _ _ => ()) ()
  return found.members

def description (q : ContextQuery) (moduleName : String) (boundaries : List (String × Json))
    (details : List (String × Json) := []) : Json :=
  Json.mkObj <| [("module",toJson moduleName),("entry",toJson q.entry),
    ("boundaries",Json.mkObj (("revision","source bytes only; compiler and libraries unbound") :: boundaries))] ++ details

end ContextQuery
end Vive.Surface.Authoring
