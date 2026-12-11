-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Model
import Vive.Surface.Operations.Diagnostics
import Vive.Surface.Provider.Plans

namespace Vive.Surface.Ownership
open Lean

structure RefusalSite where
  call : Token
  arm : Token
  callee : Provider.CallPlan

namespace RefusalEvidence

/-- Only a direct checked provider call to a scalar-error Result contributes
    an ordinary refusal edge. Named stored alternatives and cleanup are separate. -/
def select (providers : Option (Std.HashMap String Provider.CallPlan)) (types : TypeEnv)
    (checked : Option CheckedFunction) (ty : Ty) (e : Expr) (tag : Token) : Option RefusalSite := do
  guard (tag.tagName == "Err" && tag.ordinal == 0)
  let .result _ bad := ty | none
  guard (types.isScalar bad)
  let f ← checked
  guard (f.exprs[e.site.key]?.any (·.type == ty))
  let .call t _ := e | none
  guard (t.ordinal == 0)
  let .procedure name ← f.exprs[e.site.key]?.bind (·.call) | none
  let plan ← providers.bind (·[name]?)
  guard (plan.stored.isNone && plan.resident.isNone && plan.copiedWord.isNone)
  if plan.err.singleton.isSome then
    guard plan.err.outputs.isEmpty
  else
    let #[i] := plan.err.outputs | none
    let slot ← plan.formals[i]?
    guard (!slot.entry && slot.err && slot.ty == .word)
  return ⟨t, tag, plan⟩

private def siteJson (s : Site) := Json.mkObj [("line", toJson s.line), ("column", toJson s.column)]

private def tokenJson (t : Token) := (siteJson t.toSite).setObjVal! "name" (toJson t.text)

private def dutyJson (model : Model) (d : Duty) : Json :=
  Json.mkObj [("binding", tokenJson d.source), ("nominal", toJson d.ty.spelling),
    ("finalizer", toJson model.finalizers[d.ty.spelling]?), ("retained", toJson d.retained),
    ("policy", toJson (d.policy.map fun p => match p with | .keep => "keep" | .replace => "replace"))]

/-- The entire bounded live duty stack, not a subset that can hide an obligation. -/
def explain (path caller : String) (r : RefusalSite) (actual : Site) (call : Token) (formal : String)
    (finalizer : Provider.CallPlan) (model : Model) (live : List Duty) (chosen held : Duty) : Option Json := do
  guard (actual.ordinal == 0 && call.ordinal == 0)
  guard (live.length ≤ 8 && live.all (fun d => d.operand.isNone && d.source.ordinal == 0))
  guard (finalizer.stored.isNone && finalizer.resident.isNone && finalizer.copiedWord.isNone)
  let #[index] := finalizer.inputs | none
  let slot ← finalizer.formals[index]?
  guard (slot.entry && !slot.ok && !slot.err && !Provider.hasLoan slot)
  let edge := Json.mkObj [("kind", "ordinary-provider-refusal"), ("call", tokenJson r.call),
    ("arm", tokenJson r.arm), ("provider", toJson r.callee.callee),
    ("errorFormals", toJson (r.callee.err.outputs.filterMap (fun i => r.callee.formals[i]?.map (·.name)))),
    ("errorSingleton", toJson (r.callee.err.singleton.map toString))]
  let summary := Json.mkObj [("rule", "VC-004"), ("diagnosticRule", "VC-018"),
    ("transition", "blocked-finalizer-transfer"), ("source", toJson path), ("caller", toJson caller),
    ("actual", siteJson actual), ("call", tokenJson call), ("sourceFormal", toJson formal),
    ("provider", toJson finalizer.callee), ("coreFormal", toJson slot.name),
    ("chosen", dutyJson model chosen), ("held", dutyJson model held), ("edge", edge)]
  return Json.mkObj [("kind", "owner-refusal-evidence/1"), ("summary", summary),
    ("liveDuties", toJson (live.map (dutyJson model))), ("syntheticCleanup", toJson false)]

end RefusalEvidence
end Vive.Surface.Ownership
