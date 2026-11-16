-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Json
import Vive.Surface.Provider
import Vive.Surface.Host

namespace Vive.Surface.Provider

open Lean (Json toJson)

private def obj := Json.mkObj

partial def typeJson (t : Core.Ty) : Json := Id.run do
  let unary := fun (k : String) (t : Core.Ty) => obj [("kind",toJson k),("element",typeJson t)]
  match t with
  | .var n => return obj [("kind","parameter"),("name",toJson n)]
  | .named "mutslice" [a] => return unary "mutslice" a
  | .named n as => return obj [("kind","nominal"),("name",toJson n),("arguments",toJson (as.map typeJson))]
  | .buf a => return unary "buffer" a
  | .slots a => return unary "slots" a
  | .compact a => return unary "compact" a
  | .ref a => return unary "ref" a
  | .slice a => return unary "slice" a
  | .host (.record n) => return obj [("kind","host-record"),("name",toJson n)]
  | .host (.slice e) => return unary "host-slice" (.host e.type)
  | _ => return obj [("kind",toJson t.spelling)]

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
  return obj [("callee",Lean.toJson plan.callee),("formals",.arr formals),("inputs",Lean.toJson plan.inputs),
    ("ok",edge plan.ok),("err",edge plan.err),("stored",stored.getD .null)]

private def validHostName (name : String) :=
  !name.isEmpty && !name.toList.any (fun c => c.isWhitespace || c == Char.ofNat 0)

private def hostName (j : Json) : Except String String := do
  let n ← j.getStr?
  if !validHostName n then throw "host schemas require nonempty Core declaration names"
  return n

/-- In a saved projection the selected host schemas are authoritative. An unrelated
    nominal contributes only its name to the ambiguity check. -/
private def selectSchemas (input : Json) (roots : Array String) : Except String Json := do
  let rows ← input.getObjValAs? (Array Json) "nominals"
  let mut index : Std.HashMap String Json := {}; let mut order : Array String := #[]
  for row in rows do
    let n ← hostName (← row.getObjVal? "name")
    if index.contains n then throw s!"ambiguous Core nominal declaration: {n}"
    index := index.insert n row
    order := order.push n
  let mut pending := roots.toList
  let mut ns : Std.HashMap String Nominal := {}
  while !pending.isEmpty do
    let n := pending.head!; pending := pending.tail
    unless validHostName n do throw "host schemas require nonempty Core declaration names"
    if ns.contains n then continue
    let some row := index[n]? | throw s!"missing checked public host schema: {n}"
    unless (row.getObjValAs? Bool "hostView").toOption == some true do throw s!"{n}: requires the exact checked hostView marker"
    unless (row.getObjValAs? Bool "constructible").toOption == some true do throw s!"{n}: requires a complete available public schema"
    for key in ["anchor","fields"] do discard <| row.getObjVal? key
    discard <| row.getObjValAs? Bool "resource"
    discard <| row.getObjValAs? Bool "hostOwned"
    for key in ["anchor","anchorView","anchorField","pairedRoots","pairedFields"] do
      if let .ok x := row.getObjVal? key then if x != .null then throw s!"{n}: scoped host schemas are unsupported"
    if let .ok a := row.getObjVal? "alternatives" then unless (← a.getArr?).isEmpty do throw s!"{n}: host alternatives are unsupported"
    let nom ← nominalOfJson row
    let raw ← row.getObjValAs? (Array Json) "fields"
    let mut seen : Std.HashSet String := {}
    for (r,f) in raw.zip nom.fields.toArray do
      let _ ← hostName (← r.getObjVal? "name")
      if seen.contains f.name then throw s!"{n}: duplicate host field name: {f.name}"
      seen := (seen : Std.HashSet String).insert f.name
      unless r == obj [("name",toJson f.name),("ty",typeJson f.ty)] do throw s!"{n}: malformed or unsupported host field metadata"
      match ← Host.sourceType f.ty with
      | .host child | .hostSlice (.host child) => pending := child :: pending
      | _ => pure ()
    ns := ns.insert n nom
  let c : Catalog := {nominals := ns, nominalOrder := order}
  discard <| Host.schemas c roots
  return .arr (order.filterMap fun n => ns[n]?.map fun nom => obj [
    ("name",toJson n),("hostView",.bool true),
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
    unless hostRoots.isEmpty do discard <| selectSchemas input hostRoots
    let typeArgs ← ((r.getObjValAs? (Array Json) "typeArguments").toOption.getD #[]).mapM typeOfJson
    let plan ← bindCall c name typeArgs args (.words (← r.getObjValAs? Nat "successCount") (← r.getObjValAs? Nat "errorCount"))
    return plan.toJson
  | action => throw s!"unknown provider inquiry '{action}'"

end Vive.Surface.Provider
