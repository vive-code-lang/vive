-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Promises
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Json

namespace Vive.Compiler.Package.Promises
open Core Lean

def dataName? (d : Source.Declaration) : Option String := do
  let words := (Source.recordModifiers d.header.words).2.2
  let words := if words.head? == some "static" then words.tail else words
  let kind :: name :: _ := words | none
  guard (kind != "import" && kind != "frame")
  return Source.Targets.name name

/-- The record a caller can construct or inspect, including source defaults. -/
def nominalShape (records : List Record) (r : Record) (h : Option Source.Declaration) : Json :=
  let n := Declarations.nominal records none r
  let selections := h.toList.flatMap fun d => (Source.RecordMembers.selections d.words).2
  let visible := n.constructible || r.openCases
  let defaults := if n.constructible then h.bind (·.fieldDefaults?) else none
  let order := if visible then (r.fields.filter (·.isOrderField)).map (·.name) else []
  let payloads := if visible && !r.cases.isEmpty then r.fields.map (·.name) else []
  (toJson {n with disposer := none}).mergeObj <| Json.mkObj <|
    Json.opt "fieldDefaults" defaults ++ Json.opt "emptyValue" r.emptyValue? ++
    [("order",toJson order),("payloads",toJson payloads),
     ("selections",toJson selections),("vtable",toJson r.vtable)]

def nominalRows (identity : String) (modules : List Surface.Package.Interface)
    (records : List Record) (frames : List Source.Declaration) : TypeRows := fun wanted =>
  let exports := (Surface.Package.exportedNames identity modules (·.nominals)).filter fun e => wanted e.name
  if exports.isEmpty then [] else
    let index := Analysis.toMap records fun r => (r.name,r)
    let headers := Std.HashMap.ofList (frames.filterMap fun d =>
      if d.procedure.isSome then none else (dataName? d).map (·,d))
    exports.filterMap fun e => do
      let r ← index[e.symbol]?
      return (e.name,nominalShape records r headers[e.symbol]?)

end Vive.Compiler.Package.Promises
