-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Views
import Vive.Surface.Concurrency.Admission

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open Vive.Surface.Concurrency (checkedStatements scopes scope)
open ViveProofs.Expressions

abbrev Declarations := Vive.Compiler.Correspondence.Catalog
abbrev Frontend := Vive.Surface.Frontend

/-- A source of resolved callable definitions. Both the parent
    declaration and the independent lexical interpreter are read
    from this same source. -/
class Origin (α : Type) where
  program : α → Borrowed.Program
  parents : α → List String → List String := fun _ members => members
  scopeKey : α → String → Vive.Surface.Token → String := fun _ _ t => t.text
  parent : α → String → Result Vive.Surface.CheckedFunction
  reader (src : α) (linked : Checked) (names : Vive.Compiler.Correspondence.Selection.Names) :
    Result (Verifier (program src) × (String → String))

def Origin.check [Origin α] (src : α) (p : Checked) (names : Vive.Compiler.Correspondence.Selection.Names)
    (name target : String) (denials : Denials) (nominal : Bool) (layout : Encoding) (linked : Checked := p) :
    Result (Borrowed.Certificate (Origin.program src) p name target denials false nominal layout) := do
  let (reader,symbol) ← Origin.reader src linked names
  Borrowed.verify reader p symbol name target denials false nominal layout

instance : Origin Frontend where
  program := fun f => Borrowed.Program.ofModule f.checked
  parent f name := match f.checked.functions.find? (·.decl.name.text == name) with
    | some fn => .ok fn
    | none => .error s!"missing scope parent '{name}'"
  reader f _ names := Borrowed.frontendVerifier f names

instance : Origin Declarations where
  program := Borrowed.Program.catalog
  parent cat name := do
    let some (.value value) ← cat name | throw s!"missing lexical scope parent '{name}'"
    return value.fn
  reader cat _ names := .ok (Borrowed.catalogVerifier cat,physical names)

variable {α : Type} [Origin α]

abbrev Selector := Views.Selector

abbrev Translation (src : Result α) (built : Result Checked) (root target : String) (nominal := false) (select : Selector := Checked.prepareRoots) :=
  Views.Translation Origin.program src built root target false nominal (select := select)

def translate (src : Result α) (input : Result Checked) (name target : String) (nominal := false) (select : Selector := Checked.prepareRoots) :
    Result (Translation src input name target nominal select) :=
  Views.Translation.project _ (fun _ => .packet) src input name target
    (fun f original graph names => Origin.check f graph names name target [] nominal .packet original) select

/-- Extract the names of the single authored scope in order of
    launch, retaining each observable binder's original spelling. -/
def observations (front : α) (name : String) : Result Denials := do
  let fn ← Origin.parent front name
  let some body := checkedStatements fn | throw "missing parent statements"
  let [(token,block)] := (body.flatMap scopes).toList | throw "expected one lexical task scope"
  let plan ← scope fn.path token block
  return plan.children.toList.map (fun job => (Origin.scopeKey front name token,job.name.text))

end ViveProofs.Scheduling.Admission
