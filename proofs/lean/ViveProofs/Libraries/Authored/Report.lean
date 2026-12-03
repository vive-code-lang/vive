-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog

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
def verdict : Assessment q → Value
  | .unavailable why => object [("status",.string "selectionError"),("error",encode why)]
  | .open_ s => object [("status",.string "open"),("selected",selected s)]
  | .mismatch s r => object [("status",.string "mismatch"),("selected",selected s),("contract",describe r.meaning)]
  | .proved r c => object [("status",.string "proved"),("selected",selected c.selected),("contract",describe r.meaning),
      ("fixed",encode c.proof.cost.fixed),("rate",encode c.proof.cost.rate)]
def positive (v : Value) : Prop := match v with
  | .object f => f.lookup "status" = some (Vive.JsonOutput.Value.string "proved")
  | _ => False
theorem positive_iff (a : Assessment q) : positive (verdict a) ↔ a.verified := by
  cases a <;> simp [verdict,positive,Assessment.verified,List.lookup]
theorem issued (r : Registry) (a : Answer lib) (ok : positive (verdict (assess r a))) :
    ∃ m, chooseRule r a.1=some m ∧ Nonempty (Certificate a.1 m) :=
  certifies r a ((positive_iff _).mp ok)
def entryKind (d : Proc) := if d.nativeLeaf.isSome then "nativeLeaf" else if d.isMethod then "method"
  else if d.params.isEmpty then "concrete" else "generic"
def reportRow (a : Answer lib) :=
  let d := a.1.authored.val
  object [("procedure",encode d.proc.sourceName),("location",encode d.proc.location),
    ("kind",encode (entryKind d.proc)),("signature",encode d.signature),("typeArguments",encode a.1.types),
    ("functional",verdict (assess registry a))]
def reportModule (lib : Inventory files) :=
  object [("path",encode lib.root),("declarations",encode lib.exports.length),("rows",encode ((scan lib).map reportRow))]

end ViveProofs.Libraries.Authored
