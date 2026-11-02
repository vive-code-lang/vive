-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

namespace Vive.HostView

open Core

private def recordName? : Ty → Option String
  | .host (.record n) | .host (.slice (.record n)) => some n
  | _ => none

/-- Only records reachable from a checked signature or local appear in its
    host ABI. Nested and recursive schemas retain their declaration order. -/
def schema (records : List Record) (types : List Ty) : List Record := Id.run do
  let catalog := Std.HashMap.ofList (records.map fun r => (r.name,r))
  let mut pending := (types.filterMap recordName?).eraseDups
  let mut seen := Std.HashSet.ofList pending
  for _ in [:records.length] do
    let name :: rest := pending | break
    pending := rest
    for field in catalog[name]!.fields do
      if let some child := recordName? field.ty then
        unless seen.contains child do
          seen := seen.insert child
          pending := child :: pending
  return records.filter (seen.contains ·.name)

end Vive.HostView
