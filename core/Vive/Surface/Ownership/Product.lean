-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Program
import Vive.Surface.Ownership.ProductShape
import Vive.Surface.Driver.Wire

namespace Vive.Surface.Ownership.Product
open Lean

/-- Core callers may select named make, unpack and finish workers. All three use
    the physical carrier order from the checked product shape. -/
private def workers (coreName : String) (p : Shape) : Array Source.Declaration := Id.run do
  let named := fun (prefix_ : String) => (List.range (p.physical.size-1)).map (fun i => prefix_ ++ toString i)
  let inputs := named "m"
  let saved := named "s"
  let outputs := named "r"
  let child := p.physical[0]!
  let decl := fun (header : List String) (body : List (List String)) =>
    ({header := {number := 1,content := header}, body := body.toArray.map fun ws => {number := 1,content := .text ws}} : Source.Declaration)
  let word := fun (n : String) => n ++ ":word"
  let exitSlots := fun (xs : List String) => if xs.isEmpty then ["-"] else xs
  let proc := fun (suffix_ : String) (args ok err : List String) =>
    ["private","proc",coreName ++ suffix_,"in"] ++ args ++ ["ok"] ++ exitSlots ok ++ ["err"] ++ exitSlots err
  let resource := decl (["private","resource",coreName,"child:" ++ child] ++ inputs.map word) []
  let make := decl (proc "_make" (["child:" ++ child] ++ inputs.map word ++ ["box?:" ++ coreName]) (inputs ++ ["box"]) ("child" :: inputs))
    ((if saved.isEmpty then [] else ["locals" :: saved.map word]) ++ (saved.zip inputs).map (fun (s,m) => ["set",s,m]) ++
     [["pack","box","child"] ++ saved,["return","ok"]])
  let unpack := decl (proc "_unpack" (["box:" ++ coreName, "child?:" ++ child] ++ outputs.map (· ++ "?:word")) ("child" :: outputs) ["box"])
    [["unpack","box","child"] ++ outputs,["return","ok"]]
  let finish := decl (proc "_finish" ["box:" ++ coreName] [] [])
    ([["locals","child:" ++ child] ++ outputs.map word, ["unpack","box","child"] ++ outputs] ++ outputs.map (fun r => ["drop",r]) ++
     [["call",p.call.callee,"child","->","done","refused"],["done:"],["return","ok"],["refused:"],["return","err"]])
  return #[resource,make,unpack,finish]

/-- Observe a declared product or project a proposed private product from an already
    checked binding. Proposed fields do not modify the checked type environment. -/
def report (p : Program) (request : Json) : Except String Json := do
  let name ← request.getObjValAs? String "record"
  let root := p.graph.root
  let types := p.checked.types
  let canonical := fun (n : String) => if types.declared n then n else root ++ "." ++ n
  let record := canonical name
  let proposed := (request.getObjVal? "fields").toOption
  let (moduleName,fields) ← match proposed with
    | some rows => do
      if types.declared record || types.signatures.contains name then throw "proposed product collides with an existing declaration"
      unless Identifier.valid name do throw "invalid product name"
      let pairs ← fromJson? (α := Array (String × String)) rows
      unless pairs.all (fun f => Identifier.valid f.1) && allDistinct (pairs.toList.map (·.1)) do
        throw "invalid or duplicate product field name"
      pure (root,pairs.map fun (n,t) => (n,types.asType (if t == "Bool" then t else canonical t)))
    | none => do
      let some origin := p.linked.origins[record]? | throw "unknown owned record"
      pure (origin.moduleName,types.fields (.named record))
  let coreName ← match (request.getObjVal? "coreName").toOption with
    | some raw => do
      let n ← raw.getStr?
      unless Identifier.valid n && n.startsWith "Owned" && n.length > 5 && n.length ≤ 53 do
        throw "invalid internal product name"
      pure n
    | none => do
      let some physical := coreType? types (.named record) | throw "expected a declared owned product"
      pure physical
  let localName := fun n => (p.linked.origins[n]?).any (·.moduleName == moduleName)
  let d ← shape types p.providers localName fields
  let core := Export.render coreName (workers coreName d)
  let attrs := d.metadata.map fun f => Json.mkObj [("name",f.name),("kind",f.ty.spelling),
    ("leafTypes",toJson f.leaves),("width",toJson f.leaves.size),
    ("bounds", (f.bounds.map fun v => Json.arr #[Driver.integerJson v.lower,Driver.integerJson v.upper]).getD .null)]
  let physical := d.physical.mapIdx fun i ty => (if i == 0 then "child" else "m" ++ toString (i-1),ty)
  return Json.mkObj [("module",moduleName),("name",name),("coreName",coreName),
    ("ownerField",d.fields[0]!.1),("ownerNominal",d.fields[0]!.2.spelling),("terminalName",d.terminal),
    ("terminalProcedure",d.call.callee),("sourceSingletons",toJson #[d.call.ok.singleton,d.call.err.singleton]),
    ("logicalFields",toJson (d.fields.map fun (n,t) => (n,t.spelling))),("coreFields",toJson physical),
    ("metadata",.arr attrs),("metadataWords",toJson (d.physical.size-1)),("core",core.text)]

end Vive.Surface.Ownership.Product
