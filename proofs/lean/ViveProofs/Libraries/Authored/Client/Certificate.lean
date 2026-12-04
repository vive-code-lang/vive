-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Client.Enumeration
import ViveProofs.Libraries.Authored.Client.Execution

/-! The functional proof runs on the selected worker of the original
    client and covers every input of its declared model. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Client
variable {lib : Inventory files} {s : Root lib.checked root} {q : Query lib}
structure Certificate (s : Root lib.checked root) (q : Query lib) (model : Rule) where
  installed : Installed s q
  proof : model.guarantee.Proof model.spec s.graph installed.val.proc
theorem Certificate.executes (c : Certificate s q model) (x : model.Input) :
    model.guarantee.runs c.proof (model.spec x) := model.guarantee.executed c.proof x
theorem Certificate.returns (c : Certificate s q model) (x : model.Input) :
    (model.guarantee.expectation (model.spec x)).run s.graph c.installed.val.proc := model.guarantee.observes c.proof x
def Installed.verify? (i : Installed s q) (m : Rule) : Option (Certificate s q m) :=
  (m.read? s.graph i.val.proc).map (Certificate.mk i)
def Root.certify (q : Query lib) (s : Root lib.checked root) (m : Rule) : Result (Certificate s q m) := do
  let some i := s.lookup? q | throw s!"{root}: no installed {q.inst.spelling}"
  let some c := i.verify? m | throw s!"{q.inst.spelling}: unrecognized {m.meaning.model} body"
  return c

open Vive.JsonOutput (object encode)
def verdict (registry : Registry) (i : Installed s q) :=
  match chooseRule registry q with
  | none => object [("status",.string "open")]
  | some r => match i.verify? r with
    | none => object [("status",.string "mismatch"),("contract",describe r.meaning)]
    | some c => object ([("status",Vive.JsonOutput.Value.string "proved"),("contract",describe r.meaning)] ++ costFields (r.guarantee.cost? c.proof))
theorem issued (registry : Registry) (i : Installed s q) (h : positive (verdict registry i)) :
    ∃ m,chooseRule registry q=some m ∧ ∃ c : Certificate s q m,c.installed=i := by
  unfold verdict at h
  split at h
  · simp [positive,List.lookup,object] at h
  rename_i model chosen
  cases ok : model.read? s.graph i.val.proc <;> simp [Installed.verify?,ok,positive,List.lookup,object] at h
  rename_i proof
  exact ⟨model,chosen,⟨i,proof⟩,rfl⟩

def reportRow (registry : Registry) (r : Row s) (model : Result s.Model := s.interpret) :=
  let d := r.1.authored.val
  let b := r.2.val
  object [("procedure",encode (lib.spelling d.proc)),("location",encode d.proc.location),
    ("kind",encode (entryKind d.proc)),("signature",encode d.signature),("typeArguments",encode r.1.types),
    ("instance",encode b.inst.spelling),("symbol",encode b.symbol),("source",encode b.proc.decl.sourceName),
    ("origin",encode b.proc.decl.origin),("functional",verdict registry r.2),
    ("instanceExecution",execution r.2 model)]

def report (lib : Inventory files) (root : String) : Result Vive.JsonOutput.Value := do
  let s ← Root.capture lib.checked root
  let bindings := s.bindings
  let calls := bindings.flatMap Binding.calls
  let model := s.interpret
  let modules := files.texts.filterMap fun (origin,_) =>
    let i := lib.inModule origin
    let rows := within i bindings calls
    let registry := i.rules
    if rows.isEmpty then none else some <| object
      [("path",encode i.root),("rows",encode (rows.map fun row => reportRow (lib := i) registry row model))]
  return object [("path",encode lib.root),("root",encode root),("workers",encode s.graph.procs.length),("modules",encode modules)]
end Client

end ViveProofs.Libraries.Authored
