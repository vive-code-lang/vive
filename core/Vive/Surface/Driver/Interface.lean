-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Wire
import Vive.Surface.Driver.Fingerprint
import Vive.Surface.Effects
import Vive.Surface.Layout
import Vive.Surface.Host
import Vive.Surface.SyntaxJson

namespace Vive.Surface.Driver
open Lean

def typeJson : Ty → Json
  | .result ok err => json [("Result",.arr #[typeJson ok,typeJson err])]
  | .host n => json [("host",n)]
  | ty => toJson ty.spelling

/-- Tooling provenance for a checked closed instance, not a public generic API. -/
def templateInstanceJson (origin : TemplateOrigin) : Json :=
  json [("declaration",toJson origin.declaration),("binder",toJson origin.binder),
    ("argument",typeJson origin.argument),("requests",.arr <| origin.requests.map fun request =>
      json [("function",toJson request.functionName),("source",toJson request.path),
        ("line",toJson request.site.line),("column",toJson request.site.column),
        ("ordinal",toJson request.site.ordinal)])]

def profile (functions : Array CheckedFunction) (internalBytes := false) : String := Id.run do
  let params := functions.flatMap (fun f => f.params.map (·.2))
  if params.contains (.view .mutableBytes) then return "scalar-0-mutable-bytes"
  if params.any (fun t => t matches .host _) then return "scalar-0-readonly-host"
  if params.contains (.view .words) then return "scalar-0-readonly-words"
  if params.contains (.view .bytes) then return if internalBytes then "scalar-0-internal-byte-views" else "scalar-0-readonly-bytes"
  return "scalar-0"

structure Interface where
  moduleName : String
  root : ParsedModule
  checked : CheckedModule
  publicNames : Std.HashMap String String
  publicTypes : Std.HashSet String
  provider : Option Provider.Catalog := none
  internalBytes : Bool := false
  deriving Inhabited

def functionDecl (fn : CheckedFunction) : Option FunctionDecl :=
  match fn.decl.value with | .function f => some f | _ => none

def access (fn : CheckedFunction) : Json := json <|
  (functionDecl fn).toList.flatMap fun f => f.params.toList.filterMap fun p =>
    if p.mode == .value then none else some (p.name.text,toJson p.mode.spelling)

def parameters (fn : CheckedFunction) : Json :=
  .arr (fn.params.map fun (name,ty) => .arr #[toJson name,typeJson ty])

def originFields (env : TypeEnv) (fn : CheckedFunction) : List (String × Json) :=
  let loans := env.residentInputs.getD fn.decl.name.text #[]
  let origins := loans.toList.map fun loan =>
    (fn.params[loan.residentInput]!.1,toJson fn.params[loan.parentInput]!.1)
  if origins.isEmpty then [] else [("origins",json origins)]

def apiSignature (env : TypeEnv) (fn : CheckedFunction) : Json := json <|
  [("parameters",parameters fn),("result",typeJson fn.result)] ++ originFields env fn ++
  (Effects.annotation fn).toList.map fun e => ("effects",toJson (e.map (·.text)))

private def defSites (fn : CheckedFunction) : Json := .arr <| (fn.exprs.toList.filter (fun (site,_) => site.1 != 0)).toArray.map fun ((ln,col),v) =>
  json ([("line",toJson ln),("column",toJson col),("type",typeJson v.type)] ++
    v.constant.toList.map fun n => ("constant",integerJson n))

private def schemaJSON : Ty → Json
  | .rawWord => json [("kind","word")]
  | .named "Bool" => json [("kind","bool")]
  | .text => json [("kind","str")]
  | .host n => json [("kind","host-record"),("name",n)]
  | .hostSlice t => json [("kind","host-slice"),("element",schemaJSON t)]
  | t => toJson t.spelling

private def domainJson (d : NumericDomain) := Json.arr #[integerJson d.lower,integerJson d.upper]
private def recordJson (fields : Array (String × Ty)) :=
  Json.arr (fields.map fun (n,t) => .arr #[toJson n,typeJson t])
private def sumJson (alts : Array (String × Array Ty)) :=
  Json.arr (alts.map fun (n,ts) => .arr #[toJson n,.arr (ts.map typeJson)])

def Interface.lookup (i : Interface) (name : String) : Except String CheckedFunction := do
  let canonical := i.publicNames.getD name name
  let some fn := i.checked.functions.find? (fun f => f.decl.name.text == canonical) |
    failAt "<source>" (Site.atPosition 1 1) "S_ENTRY" "entry must name a public function"
  unless i.publicNames.contains name do failAt "<source>" (Site.atPosition 1 1) "S_ENTRY" "entry must name a public function"
  return fn

def hasRecordBoundary (env : TypeEnv) (fn : CheckedFunction) : Bool :=
  ((fn.params.map (·.2)).push fn.result).any env.hasRecord

def hasOwner (env : TypeEnv) (ty : Ty) : Bool :=
  (Ownership.coreType? env ty).isSome || env.hasResident ty

def nativeRecord (i : Interface) (fn : CheckedFunction) : Bool :=
  let env := i.checked.types
  let contract := (fn.params.map (·.2)).push fn.result
  hasRecordBoundary env fn && !contract.any (hasOwner env)

def sourceOnly (i : Interface) (fn : CheckedFunction) : Bool :=
  let env := i.checked.types
  ((fn.params.map (·.2)).push fn.result).any (hasOwner env)

def Interface.hostEntry (i : Interface) (name : String) : Except String CheckedFunction := do
  let fn ← i.lookup name
  if sourceOnly i fn then
    failAt fn.path fn.decl.name.toSite "S_ENTRY" s!"{name} has a Source-only signature; no admitted native layout is available"
  return fn

def flatLayout (env : TypeEnv) (fn : CheckedFunction) : Json := Id.run do
  let mut offset := 0
  let mut args := #[]
  for (name,ty) in fn.params do
    let width := env.width ty
    args := args.push (.arr #[toJson name,toJson offset,toJson width])
    offset := offset+width
  let out := env.width fn.result
  let slots := fun (base count : Nat) => (List.range count).map fun n => "v" ++ toString (n+base)
  return json [("carrier","word-leaves-v1"),("parameters",.arr args),("result_words",toJson out),
    ("input_formals",toJson (slots out offset)),("output_formals",toJson (slots 0 out))]

def selectedTypes (env : TypeEnv) (roots : Array Ty) : Std.HashSet String := Id.run do
  let mut seen := {}
  let mut todo := roots.toList
  while !todo.isEmpty do
    let t := todo.head!
    todo := todo.tail!
    if seen.contains t.spelling then continue
    seen := seen.insert t.spelling
    if env.isRecord t then todo := ((env.fields t).map (·.2)).toList ++ todo
    if env.isOutcome t then todo := ((env.alternatives t).flatMap (·.2)).toList ++ todo
  return seen

def hostSchemasFor (provider : Option Provider.Catalog) (roots : Array String) : Except String (Array Json) := do
  if roots.isEmpty then return #[]
  let some catalog := provider | throw "host schemas require a checked Core provider"
  let selected ← Host.schemas catalog roots
  return catalog.nominalOrder.filterMap fun (n : String) => selected[n]?.map fun fields =>
    json [("name",toJson n),("hostView",true),("fields",.arr (fields.map fun (member,t) => json [("name",member),("type",schemaJSON t)]))]

def hostSchemas (i : Interface) (functions : Array CheckedFunction) : Except String (Array Json) :=
  hostSchemasFor i.provider <| functions.flatMap fun fn => fn.params.filterMap fun (_,ty) => match ty with
    | .host n => some n | _ => none

def schemeRoots (env : TypeEnv) (scheme : NumericScheme) : Array Ty := Id.run do
  let .function fn := scheme.decl.value | return #[]
  let binders := fn.typeParameters.map (·.text)
  return fn.params.filterMap fun p => do
    let ref ← p.type
    if binders.contains ref.spelling then none else some (env.resolve ref)

/-- Resolve the request to named checked functions and numeric schemes. -/
def Interface.selectApi (i : Interface) (entry : Option String) :
    Except String (Array (String × CheckedFunction) × Array (String × NumericScheme)) := do
  let mut functions := #[]
  let mut schemes : Array (String × NumericScheme) := #[]
  let schemeIndex := Std.HashMap.ofList (i.checked.numericSchemes.toList.map fun s => (s.decl.name.text,s))
  if let some n := entry then
    let canonical := i.publicNames.getD n n
    if i.publicNames.contains n then
      if let some scheme := schemeIndex[canonical]? then schemes := #[(n,scheme)]
      else functions := #[(n,← i.lookup n)]
    else functions := #[(n,← i.lookup n)]
  else
    let byName := Std.HashMap.ofList (i.checked.functions.toList.map fun f => (f.decl.name.text,f))
    for (localName,canonical) in i.publicNames do
      if let some fn := byName[canonical]? then functions := functions.push (localName,fn)
      if let some scheme := schemeIndex[canonical]? then schemes := schemes.push (localName,scheme)
  return (functions,schemes)

/-- Describe each selected procedure and collect the record names whose
    native layout is part of its interface. -/
def Interface.definitions (i : Interface) (functions : Array (String × CheckedFunction)) :
    Array (String × Json) × Std.HashSet String := Id.run do
  let env := i.checked.types
  let mut definitions := #[]
  let mut nativeRecords : Std.HashSet String := {}
  for (n,fn) in functions do
    let mut defn := apiSignature env fn
    let contract := (fn.params.map (·.2)).push fn.result
    let onlySurface := sourceOnly i fn
    if nativeRecord i fn then
      defn := defn.setObjVal! "native_words" (flatLayout env fn)
      for name in selectedTypes env contract do if env.records.contains name then nativeRecords := nativeRecords.insert name
    if onlySurface then defn := defn.setObjVal! "surface_only" true
    let modes := access fn
    if (onlySurface || contract.any (fun t => t matches .view _ | .host _)) && modes != json [] then
      defn := defn.setObjVal! "access" modes
    definitions := definitions.push (n,defn)
  return (definitions,nativeRecords)

/-- Render the selected functions, numeric schemes and their reachable types.
    A bulk request also includes the module's public type declarations. -/
def Interface.describeApi (i : Interface) (functions : Array (String × CheckedFunction))
    (schemes : Array (String × NumericScheme)) (includeTypes : Bool) : Except String Json := do
  let env := i.checked.types
  let fs := functions.map (·.2)
  let roots := (fs.flatMap fun fn => (fn.params.map (·.2)).push fn.result) ++
    schemes.flatMap (schemeRoots env ·.2)
  let roots := if includeTypes then roots ++ i.publicTypes.toArray.map Ty.named else roots
  let used := selectedTypes env roots
  let (definitions,nativeRecords) := i.definitions functions
  let fields : Object := [("functions",json definitions.toList),("profile",toJson (profile fs i.internalBytes)),("module",i.moduleName)]
  let fields := if schemes.isEmpty then fields else
    ("schemes",json <| schemes.toList.map fun (name,scheme) =>
      (name,SyntaxJson.numericScheme scheme.decl (Ty.spelling ∘ env.resolve))) :: fields
  let fields := ("domains",json (used.toList.filterMap fun n =>
    (env.domain (.named n)).map fun d => (n,domainJson d))) :: fields
  let records := env.records.toList.filterMap fun (n,r) => if used.contains n then some (n,recordJson r) else none
  let fields := if records.isEmpty then fields else ("records",json records) :: fields
  let recordWords := nativeRecords.toList.map fun n => (n,Json.arr <| (Layout.recordFields env (.named n)).map fun f =>
    .arr #[toJson f.name,toJson f.offset,toJson f.width])
  let fields := if recordWords.isEmpty then fields else ("record_words",json recordWords) :: fields
  let sums := env.sums.toList.filterMap fun (n,s) => if used.contains n then some (n,sumJson s) else none
  let fields := if sums.isEmpty then fields else ("sums",json sums) :: fields
  let resources := (env.resources.toList.map (·.1)).filter used.contains |>.mergeSort
  let fields := if resources.isEmpty then fields else ("resources",toJson resources) :: fields
  let hosts ← hostSchemas i fs
  let fields := if hosts.isEmpty then fields else ("hosts",.arr hosts) :: fields
  return json fields

/-- The selected semantic contract supplied to the fingerprint. -/
def Interface.contract (i : Interface) (entry : Option String) : Except String Json := do
  let (functions,schemes) ← i.selectApi entry
  i.describeApi functions schemes entry.isNone

def Interface.api (i : Interface) (entry : Option String := none) : Except String Json := do
  let contract ← i.contract entry
  return contract.setObjVal! "fingerprint" (apiFingerprint contract)

def Interface.inspect (i : Interface) (observations := false) : Except String Json := do
  let publicSymbols := Std.HashSet.ofList (i.publicNames.toList.map (·.2))
  let functions := i.checked.functions.toList.map fun f =>
    let n := f.decl.name.text
    let data := (apiSignature i.checked.types f).mergeObj (json [("public",toJson (publicSymbols.contains n)),("access",access f),
      ("effects",toJson f.effects),("calls",toJson f.calls),
      ("parameter_widths",toJson (f.params.map (fun p => i.checked.types.width p.2))),("result_width",toJson (i.checked.types.width f.result))])
    let data := match f.templateOrigin with
      | some origin => data.setObjVal! "template_instance" (templateInstanceJson origin)
      | none => data
    (n,if observations then data.setObjVal! "expressions" (defSites f) else data)
  let types := i.checked.types
  let result := json [("api",← i.api),("functions",json functions),("module",i.moduleName),
    ("domains",json <| types.domains.toList.map fun (n,d) => (n,domainJson d)),
    ("records",json <| types.records.toList.map fun (n,r) => (n,recordJson r)),
    ("sums",json <| types.sums.toList.map fun (n,s) => (n,sumJson s)),
    ("resources",toJson (types.resources.toList.map (·.1)))]
  if i.checked.numericSchemes.isEmpty then return result
  let schemes := i.checked.numericSchemes.toList.map fun scheme =>
    let instances := (i.checked.functions.filter fun f =>
      f.templateOrigin.any (·.declaration == scheme.decl.name.text)).map (·.decl.name.text)
    (scheme.decl.name.text,(SyntaxJson.numericScheme scheme.decl).setObjVal! "checked_instances" (toJson instances.qsort))
  return result.setObjVal! "schemes" (json schemes)

end Vive.Surface.Driver
