-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Core.IR.Record

namespace Vive.HostView

open Core

/-- The last component selects a field of a possibly qualified record. -/
def projectedField? (name : String) : Option (String × String) := do
  let parts := name.splitOn "."
  guard (parts.length ≥ 2)
  return (String.intercalate "." parts.dropLast, parts.getLast!)

namespace Schema

def recordName? : Ty → Option String
  | .host (.record n) | .host (.slice (.record n)) => some n
  | _ => none

abbrev Catalog := Std.HashMap String Record

def catalog (records : List Record) : Catalog := .ofList (records.map fun r => (r.name,r))

def children (rows : Catalog) (name : String) : List String :=
  match rows[name]? with
  | none => []
  | some r => r.fields.filterMap fun f => recordName? f.ty

end Schema

open Schema

/-- Only records reachable from a checked signature or local appear in its
    host ABI. Nested and recursive schemas retain their declaration order. -/
def schema (records : List Record) (types : List Ty) : List Record :=
  let roots := types.filterMap recordName?
  if roots.isEmpty then [] else
  let rows := catalog records
  match Analysis.Reachable.foldFromRoots roots id (fun n => .ok (children rows n)) (fun _ _ => ()) () with
  | .ok found => records.filter (found.members.contains ·.name)
  | .error _ => []

end Vive.HostView
