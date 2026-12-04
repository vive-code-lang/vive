-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog
import ViveProofs.Libraries.Authored.Display

/-! Report every declaration and each requested specialization.
    The proved status carries a reference execution certificate
    for the named model. Other rows preserve their declaration
    and diagnostic or selected worker identity. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

open Vive.JsonOutput (Value encode object)
variable {lib : Inventory files} {q : Query lib}

def describe (m : Meaning) := object
  [("model",encode m.model),("input",encode m.input),("success",encode m.success),
   ("refusal",encode m.refusal),("frame",encode m.frame),("costUnit",encode m.unit)]

def selected (s : Selected q) :=
  let p := s.proc.decl
  object [("name",encode p.name),("source",encode p.sourceName),("location",encode p.location),
          ("inputs",encode (p.args.map fun x => (x.name,x.ty.spelling))),("workers",encode s.graph.procs.length)]
def costFields : Option Reference.Library.Adapter.Cost → List (String × Value)
  | some c => [("guarantee",.string "counted"),("fixed",encode c.fixed),("rate",encode c.rate)]
  | none => [("guarantee",.string "postcondition")]
def verdict : Assessment q → Value
  | .unavailable why => object [("status",.string "selectionError"),("error",encode why)]
  | .open_ s => object [("status",.string "open"),("selected",selected s)]
  | .mismatch s r => object [("status",.string "mismatch"),("selected",selected s),("contract",describe r.meaning)]
  | .proved r c => object ([("status",.string "proved"),("selected",selected c.selected),("contract",describe r.meaning)] ++ costFields c.cost?)
def positive (v : Value) : Prop := match v with
  | .object f => f.lookup "status" = some (Vive.JsonOutput.Value.string "proved")
  | _ => False
theorem positive_iff (a : Assessment q) : positive (verdict a) ↔ a.verified := by
  cases a <;> simp [verdict,positive,Assessment.verified,List.lookup]
theorem issued (r : Registry) (a : Answer lib) (ok : positive (verdict (assess r a))) :
    ∃ m, chooseRule r a.1=some m ∧ Nonempty (Certificate a.1 m) :=
  certifies r a ((positive_iff _).mp ok)
namespace Closed
def verified {s : Selected q} (c : Certificate s) := object
  [("status",.string "proved"),("contract",Display.formula c.contract),
   ("namedSteps",encode c.before.cost.fixed),("selectedSteps",encode c.after.cost.fixed)]
def report (v : Result (Selected q)) := match v with
  | .error e => object [("status",.string "selectionError"),("error",encode e)]
  | .ok s => match certify s with
    | .error e => object [("status",.string "open"),("reason",encode e)]
    | .ok c => verified c
theorem issued (v : Result (Selected q)) (ok : positive (report v)) :
    ∃ (s : Selected q) (c : Certificate s), v=.ok s ∧ certify s=.ok c ∧ report v=verified c := by
  cases v with
  | error e => simp [report,positive,List.lookup] at ok
  | ok s =>
    cases h : certify s with
    | error e => simp [report,h,positive,List.lookup] at ok
    | ok c => exact ⟨s,c,rfl,h,by simp [report,h]⟩
end Closed

def entryKind (d : Proc) := if d.nativeLeaf.isSome then "nativeLeaf" else if d.isMethod then "method"
  else if d.params.isEmpty then "concrete" else "generic"
def reportRow (a : Answer lib) :=
  let d := a.1.authored.val
  object [("procedure",encode d.proc.sourceName),("location",encode d.proc.location),
    ("kind",encode (entryKind d.proc)),("signature",encode d.signature),("typeArguments",encode a.1.types),
    ("functional",verdict (assess lib.rules a)),("specialization",Closed.report a.2)]
def reportModule (lib : Inventory files) :=
  object [("path",encode lib.root),("declarations",encode lib.exports.length),("rows",encode ((scan lib).map reportRow))]

end ViveProofs.Libraries.Authored
