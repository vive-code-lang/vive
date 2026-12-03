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

private def verdict {α : Type} [Admission.Origin α] {src : Result α}
    (cert : Result (Admission.Catalog src built root target nominal)) : Value :=
  match cert with
  | .error why => object [("status",encode "unsupported"),("firstUnsupported",encode why)]
  | .ok c =>
    let free := c.unrestricted
    let assumptions := ["Arguments use the checked parent ABI"] ++
      (if nominal then ["Input words satisfy the source parameter types"] else []) ++
      (if free then [] else ["Editable input ranges are disjoint from other input ranges"])
    let launches := c.keys.map (fun (group,job) => object [("scope",encode group),("worker",encode job)])
    object [("status",encode "proved"),("theorem",encode "ViveProofs.Scheduling.Admission.Catalog.results"),
      ("assumptions",encode assumptions),("unrestricted",encode free),("launches",encode launches)]

private def task {α : Type} [Admission.Origin α] (src : Result α) (built : Checked) (name target : String) : Value :=
  let check := fun nominal => Admission.translate src (.ok built) name target nominal >>= Admission.catalog
  match check false with
  | .ok cert => verdict (.ok cert)
  | .error _ => verdict (check true)

private def rows (p : Checked) (owned : CheckedProc → Bool) (cat : Catalog)
    (proof : String → String → Value) : List (String × Value) :=
  let parents := p.procs.filterMap fun q => do
    guard (owned q && Typing.body q)
    let name ← parent? cat q
    return (q.decl.name, proof name q.decl.name)
  if parents.isEmpty then [] else [("sourceTasks",object parents)]

private def retained (p : Checked) (owned : CheckedProc → Bool) (cat : Catalog) :=
  rows p owned cat (fun _ target => task (.ok cat) p target target)

/-- Scope parents are identified by the retained source body, so
    generated dispatchers and ordinary called workers stay out of
    the denominator. A missing gate is a proof gap on the parent.
    For a package `input.root` names its owning identity. -/
def sourceTasks (input : Coverage.FileInput) : List (String × Value) :=
  let p := input.program
  let owned := fun (q : CheckedProc) => q.decl.origin == input.root
  match input.evidence with
  | .standalone (some files) =>
    let src := Thunk.mk fun _ => Vive.Compiler.Correspondence.Lexical.resolveFiles files
    rows p owned (fileCatalog files p) fun name target =>
      task src.get p name target
  | .standalone none => []
  | .client catalog => retained p owned catalog
  | .package units sources =>
    let here := fun (q : CheckedProc) => (q.decl.linkageOrigin.getD q.decl.origin).startsWith (input.root ++ "/")
    retained p here (packageCatalog sources p units)

end Census
