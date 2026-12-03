-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import ViveProofs.Scheduling.Admission

/-! Validate lexical task parents against exactly the input program
    admitted by the census query, including configured grants. -/
namespace Census
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence
open Vive.Surface.Concurrency (scopes checkedStatements)
open Vive.JsonOutput (Value encode object)
open ViveProofs.Scheduling

private def parent? (cat : Catalog) (q : CheckedProc) : Option String := do
  let .ok (some (.value s)) := cat q.decl.name | none
  if s.adapter?.isSome then none else
    let body ← checkedStatements s.fn
    if body.any (fun stmt => !(scopes stmt).isEmpty) then some s.fn.decl.name.text else none

private def tasks (src : Result Vive.Surface.Frontend) (input : Checked) (name target : String) : Value :=
  match ViveProofs.Expressions.Views.check src (.ok input) name target >>= Admission.catalog with
  | .error why => object [("status",encode "unsupported"),("firstUnsupported",encode why)]
  | .ok cert =>
    let free := cert.unrestricted
    let assumptions := ["Arguments use the checked parent ABI"] ++
      (if free then [] else ["Editable input ranges are disjoint from other input ranges"])
    let launches := cert.keys.map (fun (group,job) => object [("scope",encode group),("worker",encode job)])
    object [("status",encode "proved"),("theorem",encode "ViveProofs.Scheduling.Admission.Catalog.results"),
      ("assumptions",encode assumptions),("unrestricted",encode free),("launches",encode launches)]

/-- Scope parents are identified by the retained source body, so
    generated dispatchers and ordinary called workers stay out of
    the denominator. A missing gate is a proof gap on the parent. -/
def sourceTasks (input : Coverage.FileInput) : List (String × Value) := Id.run do
  let .standalone (some files) := input.evidence | return []
  let cat := fileCatalog files input.program
  let mut parents := #[]
  for q in input.program.procs do
    if q.decl.origin != input.root || !Typing.body q then continue
    if let some name := parent? cat q then parents := parents.push (q.decl.name,name)
  if parents.isEmpty then return []
  let src := Vive.Compiler.Correspondence.Lexical.resolveFiles files
  let results := parents.toList.map fun (target,name) => (target,tasks src input.program name target)
  return [("sourceTasks",object results)]

end Census
