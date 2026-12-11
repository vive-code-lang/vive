-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Interface
import Vive.Surface.Package.TypeGraph
import Lean.Data.Json.FromToJson

/-! Encode public package headers and decode their type and member tables.
    A published header pins the owners of reachable qualified types. -/
namespace Vive.Surface.Package
open Lean

deriving instance ToJson, FromJson for NumericRequirements

def typeToJson : TypeRef → Json
  | .named t => toJson t.text
  | .host t => Json.mkObj [("host",toJson t.text)]
  | .result a b => Json.mkObj [("Result",toJson #[a.text,b.text])]

def typeFromJson (j : Json) : Result TypeRef := do
  if let .str n := j then return .named (textToken n)
  if let .ok (args : Array String) := j.getObjValAs? (Array String) "Result" then
    if let #[a,b] := args then return .result (textToken a) (textToken b)
  return .host (textToken (← j.getObjValAs? String "host"))

def typeDeclJson (d : Decl) : Json :=
  let pair := fun (label : String) (fields : Json) => Json.arr #[.str label,fields]
  match d.value with
  | .domain lo hi => pair "domain" (toJson #[lo,hi])
  | .resource fin => pair "resource" (toJson (fin.map (·.text)))
  | .record fs => pair "record" (toJson (fs.map fun (n,t) => (n.text,typeToJson t)))
  | .sum vs => pair "sum" (toJson (vs.map fun (tag,ts) => (tag.text,ts.map typeToJson)))
  | _ => .null

def typeDeclFrom (j : Json) : Result DeclValue := do
  let #[.str label,fields] ← j.getArr? | throw "invalid shared type declaration"
  match label with
  | "domain" =>
    let #[lo,hi] ← fromJson? (α := Array Int) fields | throw "invalid domain bounds"
    return .domain lo hi
  | "resource" => return .resource ((← fromJson? (α := Option String) fields).map textToken)
  | "record" =>
    let fs ← fromJson? (α := Array (String × Json)) fields
    return .record (← fs.mapM fun (s,t) => do pure (textToken s,← typeFromJson t))
  | "sum" =>
    let vs ← fromJson? (α := Array (String × Array Json)) fields
    return .sum (← vs.mapM fun (n,ts) => do pure (textToken n, ← ts.mapM typeFromJson))
  | s => throw s!"unknown shared type {s}"

def paramToJson (p : ParamDecl) :=
  Json.arr #[.str p.name.text,.str p.mode.spelling,typeToJson p.type.get!]

def originFields (params : Array ParamDecl) :=
  params.toList.filterMap fun p => p.origin.map fun q => (p.name.text, toJson q.text)

def Member.api (f : Member) : Json :=
  let exits := if f.exits.isEmpty then .null else Json.mkObj (f.exits.toList.map fun e =>
    (e.edge.text,Json.arr #[toJson (e.live.map (·.text)),toJson e.tag.text,toJson (e.payload.map (·.text))]))
  let origins := originFields f.params
  Json.mkObj <| (if origins.isEmpty then [] else [("origins",Json.mkObj origins)]) ++
    [("name",toJson f.name.text),("public",toJson f.public),("effects",toJson (f.effects.map (·.text))),
    ("params",toJson (f.params.map paramToJson)),
    ("result",typeToJson f.result),("exits",exits)]

def memberParam (j v : Json) : Result ParamDecl := do
  let #[.str n,.str mode,ty] ← v.getArr? | throw "invalid shared parameter"
  let m ← match mode with
    | "value" => pure ParamMode.value | "view" => pure .view | "edit" => pure .edit | "take" => pure .take
    | other => throw s!"unknown shared parameter mode {other}"
  let origin := (j.getObjVal? "origins").toOption.bind fun xs => (xs.getObjValAs? String n).toOption
  return {name := textToken n, mode := m, type := some (← typeFromJson ty), origin := origin.map textToken : ParamDecl}

def memberFrom (j : Json) : Result Member := do
  let name ← j.getObjValAs? String "name"
  let params ← (← j.getObjValAs? (Array Json) "params").mapM (memberParam j)
  let mut exits := #[]
  let es ← j.getObjVal? "exits"
  if es != .null then
    for edge in ["ok","err"] do
      let e ← es.getObjVal? edge
      let #[live,.str tag,fields] ← e.getArr? | throw s!"invalid {edge} exit"
      let ls ← fromJson? (α := Array String) live
      let fs ← fromJson? (α := Array String) fields
      exits := exits.push ⟨textToken edge,ls.map textToken,textToken tag,fs.map textToken⟩
  return ⟨textToken name,← j.getObjValAs? Bool "public",params,← typeFromJson (← j.getObjVal? "result"),
    (← j.getObjValAs? (Array String) "effects").map textToken,exits⟩

def jsonPairs (j : Json) : Result (List (String × Json)) := do
  let tree ← j.getObj?
  return tree.fold (fun xs k v => (k,v) :: xs) []

def readTable (j : Json) (key : String) (decode : String → Json → Result α)
    (optional := false) : Result (Std.HashMap String α) :=
  match j.getObjVal? key with
  | .error e => if optional then .ok {} else .error e
  | .ok value => do
    let rows ← jsonPairs value
    rows.foldlM (fun table (n,v) => do return table.insert n (← decode n v)) {}

def readNames (j : Json) (key : String) (optional := false) :=
  readTable j key (fun _ v => v.getStr?) optional

def readDecl (exports : Std.HashSet String) (n : String) (v : Json) : Result Decl := do
  return {name := textToken n,isPublic := exports.contains n,value := ← typeDeclFrom v}

def nameObject (names : Std.HashMap String String) :=
  Json.mkObj (names.toList.map fun (k,v) => (k,toJson v))

def baseFromApi (j : Json) : Result Interface := do
  let name ← j.getObjValAs? String "module"
  let pkg ← j.getObjValAs? String "package"
  let exports := Std.HashSet.ofList (← j.getObjValAs? (List String) "public_types")
  let core ← readNames j "core"
  let imports ← readNames j "imports"
  let typeBindings ← readNames j "typeBindings" true
  let carriers ← readNames j "carriers" true
  let nominals ← readNames j "nominals" true
  let residents ← readTable j "residents" (fun _ v => fromJson? (α := String × Nat) v) true
  let types ← readTable j "types" (readDecl exports)
  return {name,package := pkg,path := pkg ++ "/" ++ name,core,imports,typeBindings,carriers,nominals,residents,types}

def Interface.readMember (m : Interface) (row : Json) : Result Interface := do
  m.insertMember (← memberFrom row)

def Interface.readFinalizer (m : Interface) (f : Json) : Result Interface := do
  let routine ← memberFrom f
  let m ← m.insertMember routine
  return {m with privateFinalizers := m.privateFinalizers.push routine.name.text}

def schemeRow (origin name source : String) : Json := Json.mkObj [
  ("name",toJson name),("origin",toJson origin),("source",toJson source)]

def Interface.schemeRows (m : Interface) : Array Json :=
  let names := (m.schemes.toList.map Prod.fst).mergeSort
  (names.map fun name => schemeRow m.origin name m.schemes[name]!.source).toArray

def Member.typeNames (f : Member) :=
  typeChildren f.result ++ f.params.toList.flatMap (fun p => p.type.toList.flatMap typeChildren)

structure HeaderPayload where
  publicTypes : List String
  functions : Array Member
  finalizers : Array Member
  names : List String

def Interface.payload (m : Interface) : HeaderPayload :=
  let publicTypes := m.types.toList.filterMap fun (n,d) => if d.isPublic then some n else none
  let functions := m.order.filterMap fun n => m.members[n]?.bind (fun f => if f.public then some f else none)
  let finalizers := m.privateFinalizers.map (m.members[·]!)
  let roots := publicTypes ++ (functions ++ finalizers).toList.flatMap Member.typeNames
  ⟨publicTypes,functions,finalizers,(TypeGraph.visit m.types {} roots).toList⟩

def Interface.typeRows (m : Interface) (names : List String) : List (String × Json) :=
  names.filterMap fun n => m.types[n]?.map fun d => (n,typeDeclJson d)

def Interface.encode (m : Interface) (payload : HeaderPayload) : Json := Id.run do
  let publicTypes := payload.publicTypes
  let functions := payload.functions
  let finalizers := payload.finalizers
  let api := Json.mkObj [("module",toJson m.name),("package",toJson m.package),("core",nameObject m.core),
    ("types",Json.mkObj (m.typeRows payload.names)),("public_types",toJson publicTypes.mergeSort),("imports",nameObject m.imports),
    ("functions",toJson (functions.map fun f => f.api.mergeObj (Json.mkObj [("symbol",toJson (memberName m.package m.name f.name.text))])))]

  let api := if m.typeBindings.isEmpty then api else api.setObjVal! "typeBindings" (nameObject m.typeBindings)
  let schemes := m.schemeRows
  let api := if schemes.isEmpty then api else api.mergeObj (Json.mkObj [("sourceSchemes",.arr schemes)])
  let api := if finalizers.isEmpty then api else api.mergeObj (Json.mkObj [("privateFinalizers",toJson (finalizers.map Member.api))])
  let api := if m.nominals.isEmpty then api else api.mergeObj (Json.mkObj [
    ("nominals",nameObject m.nominals)])
  let api := if m.residents.isEmpty then api else api.setObjVal! "residents"
    (Json.mkObj (m.residents.toList.map fun (n,r) => (n,toJson r)))
  if m.carriers.isEmpty then return api
  return api.mergeObj (Json.mkObj [("carriers",nameObject m.carriers)])

def Interface.api (m : Interface) := m.encode m.payload

def Scope.typeOrigin (s : Scope) (m : Interface) (name : String) : Option (String × String) := do
  let (q,_) ← qualified name
  let owner ← (s.binding? m q).toOption
  return (q,owner.origin)

def Interface.pin (m : Interface) (s : Scope) (names : List String) : Interface :=
  {m with typeBindings := Std.HashMap.ofList (names.filterMap (s.typeOrigin m))}

/-- Keep type spellings from the public headers and record where each
    qualifier resolved in the declaring package's scope. -/
def Interface.publish (m : Interface) (s : Scope) : Json :=
  let payload := m.payload
  (m.pin s payload.names).encode payload

end Vive.Surface.Package
