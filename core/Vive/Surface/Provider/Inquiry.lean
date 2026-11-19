-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Json
import Vive.Surface.Provider
import Vive.Surface.Host

namespace Vive.Surface.Provider

open Lean (Json toJson)

private def obj := Json.mkObj

def CallPlan.toJson (plan : CallPlan) : Json := Id.run do
  let formals := plan.formals.map fun f => obj [("name",Lean.toJson f.name),("type",Lean.toJson f.ty.spelling),
    ("ty",typeJson f.ty),("entry",Lean.toJson f.entry),("ok",Lean.toJson f.ok),("err",Lean.toJson f.err),
    ("loanFrom",Lean.toJson f.loanFrom),("loanFromAny",Lean.toJson f.loanFromAny?),("pairedFrom",Lean.toJson f.pairedFrom?),
    ("valueInput",Lean.toJson f.valueInput?)]
  let edge := fun (e : EdgePlan) => obj [("outputs",Lean.toJson e.outputs),("singleton",Lean.toJson e.singleton)]
  let stored := plan.stored.map fun v => Id.run do
    let arms := v.arms.map fun (name,ts) => obj [
      ("name",Lean.toJson name),("types",Lean.toJson (ts.map Core.Ty.spelling)),("payload",.arr (ts.map typeJson))]
    return obj [("slot",Lean.toJson v.slot),("type",Lean.toJson v.ty.spelling),
      ("ty",typeJson v.ty),("copyable",Lean.toJson v.copyable),("arms",.arr arms)]
  return obj <| [("callee",Lean.toJson plan.callee),("formals",.arr formals),("inputs",Lean.toJson plan.inputs),
    ("ok",edge plan.ok),("err",edge plan.err),("stored",stored.getD .null)] ++
    (if plan.ownerViews.isEmpty then [] else [("ownerViews",Lean.toJson plan.ownerViews)]) ++
    (if plan.wordViews.isEmpty then [] else [("wordViews",Lean.toJson plan.wordViews)]) ++
    (match plan.resident with
      | none => []
      | some r => [("resident",obj [("role",Lean.toJson r.role),("parentInput",Lean.toJson r.parentInput),
          ("reference",Lean.toJson r.reference),("output",Lean.toJson r.output)])])

/-- In a saved projection the selected host schemas are authoritative. An unrelated
    nominal contributes only its name to the ambiguity check. -/
private def selectSchemas (input : Json) (roots : Array String) : Except String Json := do
  let nominals ← input.getObjVal? "nominals"
  let c ← Catalog.ofJson (obj [("nominals",nominals),("procedures",.arr #[])])
  let selected ← Host.schemas c roots
  return .arr (c.nominalOrder.filterMap fun n => do
    guard (selected.contains n)
    let nom ← c.nominals[n]?
    return obj [("name",toJson n),("hostView",.bool true),
      ("fields",.arr (nom.fields.toArray.map fun f => obj [("name",toJson f.name),("type",typeJson f.ty)]))])

def inquiry (r : Json) : Except String Json := do
  let input ← r.getObjVal? "providerInterface"
  match ← r.getObjValAs? String "action" with
  | "schemas" => selectSchemas input (← r.getObjValAs? (Array String) "roots")
  | "bind" =>
    let c ← Catalog.ofJson input
    let name ← r.getObjValAs? String "callee"
    let rows ← r.getObjValAs? (Array (String × Json)) "arguments"
    let args ← rows.mapM fun (n,t) => do pure (n,← typeOfJson t)
    let opts := (r.getObjVal? "providerOptions").toOption.getD .null
    let on := fun o => (opts.getObjValAs? Bool o).toOption.getD false
    if !on "experimentalWordOutcomes" then throw "structured word outcomes require the internal provider option"
    for (_,ty) in args do
      if ty == .span && !on "sourceSpanBindings" then throw "word spans require the Source span binding option"
      if ty == .bytes && !on "sourceByteBindings" && !on "experimentalByteViews" then throw "byte views require the internal provider option"
      if ty == .mutbytes && !on "sourceByteBindings" then throw "mutable bytes require normal Source provider bindings"
      if ty.isHostBorrow && !on "sourceHostBindings" then throw "host records require the Source host binding option"
    let hostRoots := args.filterMap (fun (_,t) => match t with | .host (.record n) => some n | _ => none)
    unless hostRoots.isEmpty do discard <| Host.schemas c hostRoots
    let typeArgs ← ((r.getObjValAs? (Array Json) "typeArguments").toOption.getD #[]).mapM typeOfJson
    let plan ← bindCall c name typeArgs args (.words (← r.getObjValAs? Nat "successCount") (← r.getObjValAs? Nat "errorCount"))
    return plan.toJson
  | action => throw s!"unknown provider inquiry '{action}'"

end Vive.Surface.Provider
