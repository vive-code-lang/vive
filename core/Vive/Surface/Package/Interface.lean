-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.TypeGraph
import Vive.Core.Result
import Vive.Surface.Document
import Vive.Surface.Declarations
import Vive.Surface.Elaboration
import Vive.Source.Visibility
import Lean.Data.Json.FromToJson

namespace Vive.Surface.Package
open Lean

abbrev Result := Except String

/-- Each component starts with a separator outside the UTF-8 hex alphabet. -/
def physicalName (parts : List String) : String := Id.run do
  let digits := "0123456789abcdef".toUTF8
  let digit := fun n => Char.ofNat digits[n]!.toNat
  let mut id := "mixed"
  for part in parts do
    id := id.push '_'
    for b in part.toUTF8.data do
      id := id.push (digit (b.toNat / 16)) |>.push (digit (b.toNat % 16))
  return id

/-- Shared procedure identity, also used for object-only packages. -/
def memberName (package module name : String) := physicalName [package,module,name]

/-- Required authored definition, parsed by the ordinary Source parser. It has no
    physical ABI until a downstream caller requests a checked closed instance. -/
structure SourceScheme where
  source : String
  unit : ParsedModule
  requirements : NumericRequirements
  deriving Inhabited

deriving instance ToJson, FromJson for NumericRequirements

structure Member where
  name : Token
  public : Bool
  params : Array ParamDecl
  result : TypeRef
  effects : Array Token
  exits : Array ExitDecl
  deriving Inhabited

/-- Public API, declaration order and lexical aliases belong to one logical module.
    Keep the map for lookup and the member order for stable published interfaces. -/
structure Interface where
  package : String
  name : String
  path : String
  types : Std.HashMap String Decl := {}
  members : Std.HashMap String Member := {}
  schemes : Std.HashMap String SourceScheme := {}
  order : Array String := #[]
  forwards : Std.HashMap String Decl := {}
  /-- Lexical provenance, including file-private helpers, retained only during source admission. -/
  procedureSites : Std.HashMap String (String × Site) := {}
  privateFinalizers : Array String := #[]
  core : Std.HashMap String String := {}
  imports : Std.HashMap String String := {}
  /-- Exact declaring owners of qualified type references in a published interface. -/
  typeBindings : Std.HashMap String String := {}
  nominals : Frame.TypeBindings := {}
  carriers : Std.HashMap String String := {}
  residents : Std.HashMap String (String × Nat) := {}
  deriving Inhabited

def Interface.origin (m : Interface) := m.package ++ "/" ++ m.name

def Interface.noteProcedure (m : Interface) (name path : String) (site : Site) (isPrivate : Bool) : Interface :=
  if isPrivate && m.procedureSites.contains name then m
  else {m with procedureSites := m.procedureSites.insert name (path,site)}

def Interface.procedureSite (m : Interface) (name : String) : String × Site :=
  m.procedureSites.getD name (m.path,Site.atPosition 0 0)

/-- A shared signature takes precedence over file-private declarations of the same name. -/
def Interface.privateSite? (m : Interface) (name : String) (external : Bool) : Option (String × Site) :=
  match m.members[name]? with
  | some f => if external && !f.public then some (m.procedureSite name) else none
  | none =>
    if m.core.contains name || m.forwards.contains name || m.types.contains name || m.schemes.contains name then none
    else m.procedureSites[name]?

def Interface.checkVisibility (m : Interface) (name caller : String) (site : Site) (external : Bool) : Result Unit := do
  if let some (path,decl) := m.privateSite? name external then
    let atDecl := if decl.line == 0 then path else s!"{path}:{decl.line}:{decl.column}"
    failAt caller site "S_VISIBILITY" (Source.privateMemberMessage "procedure" (m.name ++ "." ++ name) atDecl)

def Interface.insertMember (m : Interface) (f : Member) : Result Interface := do
  if m.members.contains f.name.text || m.forwards.contains f.name.text || m.schemes.contains f.name.text then throw s!"{m.path}:{f.name.line}: duplicate shared declaration {f.name.text}"
  return {m with members := m.members.insert f.name.text f, order := m.order.push f.name.text}

def singleton? (xs : Array α) : Option α :=
  if h : xs.size = 1 then some xs[0] else none

def schemeSlot (binder : Token) : Option TypeRef → Bool
  | some (.named n) => n.text == binder.text || n.text == "Bool"
  | _ => false

def schemeForm (d : Decl) (f : FunctionDecl) (binder : Token) :=
  d.isPublic && f.effects.isNone && f.exits.isEmpty && (f.body matches .statements _) &&
    schemeSlot binder f.result && f.params.all (fun p => p.mode == .value && schemeSlot binder p.type)

/-- Each required payload contains one self-contained numeric definition with
    value inputs in its binder or intrinsic Bool. -/
def schemeHeader (path : String) (source : ParsedModule) : Result Decl := do
  unless source.imports.isEmpty do throw s!"{path}: package schemes must be self-contained"
  let some d := singleton? source.declarations | throw s!"{path}: a package scheme unit must contain one definition"
  let .function f := d.value | throw s!"{path}: expected a Source scheme definition"
  let some binder := singleton? f.typeParameters | throw s!"{path}: expected one numeric binder"
  unless schemeForm d f binder do
    throw s!"{path}: package schemes require a pure public Source definition with binder/Bool inputs and result"
  return d

def schemeText (path : String) (document : Authoring.Document) (unit : ParsedModule) (d : Decl) : Result String := do
  let some first := document.characterOffset? d.span.1.toSite |
    throw s!"{path}: invalid authored scheme declaration coordinates"
  let some last := document.characterOffset? d.span.2.toSite |
    throw s!"{path}: invalid authored scheme declaration coordinates"
  let stop := last+d.span.2.text.length
  unless first <= last && stop <= document.characterLength do
    throw s!"{path}: invalid authored scheme declaration extent"
  let definition := document.extractCharacters first stop
  return "module " ++ unit.name.text ++ ";\n" ++ definition ++ "\n"

def isolatedScheme (unit : ParsedModule) (d : Decl) := {unit with imports := #[], declarations := #[d]}

def sourceScheme (path : String) (document : Authoring.Document) (unit : ParsedModule) (d : Decl) : Result SourceScheme := do
  let isolated := isolatedScheme unit d
  discard <| schemeHeader path isolated
  let source ← schemeText path document unit d
  return ⟨source,isolated,← Elaboration.checkScheme path isolated d⟩

def Interface.collectImport (path : String) (m : Interface) (i : ImportDecl) : Result Interface := do
  if let some prior := m.imports[i.alias.text]? then
    if prior != i.path.text then failAt path i.alias.toSite "S_IMPORT" s!"ambiguous shared type qualifier {i.alias.text}"
  return {m with imports := m.imports.insert i.alias.text i.path.text}

/-- Numeric declarations in the same unit share a lazily indexed document. -/
def declaredMember (path : String) (d : Decl) (f : FunctionDecl) : Result Member := do
  let some result := f.result | failAt path d.name.toSite "S_SIGNATURE" "a shared procedure needs a result contract"
  if f.params.any (·.type.isNone) then failAt path d.name.toSite "S_SIGNATURE" "a shared parameter requires an explicit type"
  return ⟨d.name,d.isPublic,f.params,result,f.effects.getD #[],f.exits⟩

def Interface.collectDeclaration (source : ParsedModule) (path : String) (body : Bool) (sourceText : String)
    (state : Interface × Option Authoring.Document) (d : Decl) : Result (Interface × Option Authoring.Document) := do
  let (m,document) := state
  match d.value with
  | .implements .. | .projection .. => return state
  | .function f =>
    let m := m.noteProcedure d.name.text path d.name.toSite (!d.isPublic)
    if body && !d.isPublic then return (m,document)
    if !f.typeParameters.isEmpty then
      unless body && !sourceText.isEmpty do
        failAt path d.name.toSite "S_UNSUPPORTED" "a package scheme requires an authored Source definition"
      if m.schemes.contains d.name.text || m.members.contains d.name.text ||
          m.types.contains d.name.text || m.core.contains d.name.text || m.forwards.contains d.name.text then
        failAt path d.name.toSite "S_DUPLICATE" "duplicate shared scheme declaration"
      let doc := match document with
        | some doc => doc
        | none => Authoring.Document.ofString sourceText
      let payload ← sourceScheme path doc source d
      return ({m with schemes := m.schemes.insert d.name.text payload},some doc)
    if !body && !(f.body matches .signature) then
      failAt path d.name.toSite "S_SIGNATURE" "a package interface declares procedures without bodies"
    if f.body matches .forwarding .. then
      if m.members.contains d.name.text || m.forwards.contains d.name.text then
        failAt path d.name.toSite "S_DUPLICATE" s!"duplicate shared declaration {d.name.text}"
      return ({m with forwards := m.forwards.insert d.name.text d,order := m.order.push d.name.text},document)
    let m ← m.insertMember (← declaredMember path d f)
    return (m,document)
  | _ =>
    if m.types.contains d.name.text || m.schemes.contains d.name.text then failAt path d.name.toSite "S_DUPLICATE" s!"duplicate shared type {d.name.text}"
    return ({m with types := m.types.insert d.name.text d},document)

def Interface.collect (m : Interface) (source : ParsedModule) (path : String) (body : Bool)
    (sourceText : String := "") : Result Interface := do
  if source.name.text != m.name then failAt path source.name.toSite "S_MODULE" s!"expected module {m.name}, found {source.name.text}"
  let m ← source.imports.foldlM (Interface.collectImport path) m
  let (m,_) ← source.declarations.foldlM (Interface.collectDeclaration source path body sourceText) (m,none)
  return m

def textToken (text : String) : Token := (Site.atPosition 0 0).token text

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

/-- Read a required definition using the ordinary Source parser and checker. -/
def Interface.readRequired (m : Interface) (row : Json) : Result Interface := do
  unless (← row.getObjValAs? String "origin") == m.origin do
    throw "package scheme origin disagrees with its logical module"
  let source ← row.getObjValAs? String "source"
  let unit ← parseModule m.path source .source
  let d ← schemeHeader m.path unit
  unless d.name.text == (← row.getObjValAs? String "name") do
    throw "package scheme name disagrees with its definition"
  m.collect unit m.path true source

def Interface.readFinalizer (m : Interface) (f : Json) : Result Interface := do
  let routine ← memberFrom f
  let m ← m.insertMember routine
  return {m with privateFinalizers := m.privateFinalizers.push routine.name.text}

def Interface.fromApi (j : Json) : Result Interface := do
  let base ← baseFromApi j
  let functions ← j.getObjValAs? (Array Json) "functions"
  let mut m ← functions.foldlM Interface.readMember base
  if let .ok value := j.getObjVal? "sourceSchemes" then
    let rows ← value.getArr?
    m ← rows.foldlM Interface.readRequired m
  if let .ok finalizers := j.getObjValAs? (Array Json) "privateFinalizers" then
    m ← finalizers.foldlM Interface.readFinalizer m
  return m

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

/-- Both unqualified imports of unique modules and package-qualified imports select
    the original module identity. A local module shadows imported short names. -/
structure Scope where
  modules : Std.HashMap String Interface := {}
  names : Std.HashMap String (List String) := {}
  deriving Inhabited

def Interface.qualifiedName (m : Interface) := (m.package.splitOn "@").head! ++ "." ++ m.name

/-- An authored local module owns its exact name, including a dotted
    name that is also another module's generated package qualifier. -/
def Scope.qualify (s : Scope) (m : Interface) (localModule : Bool) :=
  let alias := m.qualifiedName
  if localModule && s.modules.contains (m.package ++ "/" ++ alias) then s.names
  else s.names.insert alias [m.origin]

def Scope.add (s : Scope) (m : Interface) (localModule : Bool) : Scope := Id.run do
  let full := m.origin
  let names := s.qualify m localModule
  let choices := names.getD m.name []
  let names := names.insert m.name (if localModule then [full] else full :: choices)
  return {modules := s.modules.insert full m, names}

def Scope.module? (s : Scope) (name : String) : Result Interface := do
  match s.names.getD name [] with
  | [k] => return s.modules[k]!
  | [] => throw s!"unknown imported module {name}"
  | _ => throw s!"ambiguous imported module {name}"

def qualified (s : String) : Option (String × String) := do
  let k := s.splitOn "."
  let _ :: _ :: _ := k | none
  return (String.intercalate "." k.dropLast,k.getLast!)

/-- A qualified nominal may carry its defining module's exact origin.
    An archived type binding also refers to an origin in this registry.
    Source qualifiers use the declaring module's lexical imports. -/
def Scope.binding? (s : Scope) (m : Interface) (qualifier : String) : Result Interface := do
  if let some owner := s.modules[qualifier]? then return owner
  if let some origin := m.typeBindings[qualifier]? then
    let some owner := s.modules[origin]? | throw s!"unknown imported type owner {origin}"
    return owner
  s.module? (m.imports.getD qualifier qualifier)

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

def Scope.type (s : Scope) (m : Interface) (name : String) : Result (Interface × Decl) := do
  if let some (alias,n) := qualified name then
    let other ← s.binding? m alias
    if let some d := other.types[n]? then if d.isPublic then return (other,d)
  if let some d := m.types[name]? then return (m,d)
  throw s!"{m.path}: unknown or private shared type {name}"

/-- The declaring module may provide a nominal with a view type's
    ordinary spelling. An exact origin selects the original context. -/
def Interface.builtin (m : Interface) (label : String) :=
  label == "Bool" || (["Word","Bytes","Words"].contains label && !m.types.contains label)

def Scope.builtin? (s : Scope) (m : Interface) (name : String) : Option (Interface × String) := do
  if m.builtin name then return (m,name)
  unless name.contains '/' do none
  let (origin,label) ← qualified name
  let owner ← s.modules[origin]?
  if owner.builtin label then return (owner,label)
  none

def builtinSpelling (here owner : Interface) (name : String) :=
  if here.builtin name then name else owner.origin ++ "." ++ name

/-- Keep the familiar package-qualified spelling when it selects the
    intended owner here. A collision uses its full registry origin. -/
def reexportQualifier (s : Scope) (here owner : Interface) : String :=
  if (s.binding? here owner.qualifiedName).toOption.any (·.origin == owner.origin) then owner.qualifiedName
  else owner.origin

def reexportName (scope : Scope) (source from_ : Interface) (n : Token) : Result Token := do
  if let some (owner,label) := scope.builtin? from_ n.text then
    return {n with text := builtinSpelling source owner label}
  let (owner,d) ← scope.type from_ n.text
  if owner.origin == source.origin then return {n with text := d.name.text}
  return {n with text := reexportQualifier scope source owner ++ "." ++ d.name.text}

def reexported (scope : Scope) (source from_ : Interface) (t : TypeRef) : Result TypeRef := do
  let reference := reexportName scope source from_
  match t with
  | .named n => return .named (← reference n)
  | .result ok err => return .result (← reference ok) (← reference err)
  | .host _ => return t

structure ExportState where
  signatures : Std.HashMap String Member := {}
  active : Std.HashSet String := {}

structure ForwardTarget where
  owner : Interface
  callee : String
  bindings : Array (Token × Expr)

def forwardTarget (scope : Scope) (m : Interface) (name : String) (d : Decl) : Result ForwardTarget := do
  let .function {body := .forwarding t bindings,..} := d.value | throw "invalid forwarding declaration"
  let some (qualifier,callee) := qualified t.text | throw s!"{m.path}:{t.line}: forwarding requires an imported public function"
  let some targetName := m.imports[qualifier]? | throw s!"{m.path}:{t.line}: qualification requires an import of {qualifier}"
  let owner ← scope.module? targetName
  owner.checkVisibility callee (m.procedureSite name).1 t.toSite true
  return ⟨owner,callee,bindings⟩

def forwardMember (scope : Scope) (m : Interface) (d : Decl) (route : ForwardTarget) (target : Member) : Result Member := do
  let bound := Std.HashSet.ofList (route.bindings.toList.map (·.1.text))
  let mut params := #[]
  for p in target.params do
    unless bound.contains p.name.text do
      params := params.push {p with type := some (← reexported scope m route.owner p.type.get!)}
  return {name := d.name,public := true,params,result := ← reexported scope m route.owner target.result,
          effects := target.effects,exits := #[]}

private def owners (s : Scope) := default :: s.modules.toList.map Prod.snd

private theorem imported_owner {s : Scope} (run : s.module? n = .ok m) : m ∈ owners s := by
  unfold Scope.module? at run
  split at run <;> try contradiction
  rename_i key _
  cases Except.ok.inj run
  rw [Std.HashMap.getElem!_eq_getD_default,Std.HashMap.getD_eq_getD_getElem?]
  cases hit : s.modules[key]? with
  | none => exact .head _
  | some module => exact .tail _ (List.mem_map.mpr ⟨(key,module),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit,rfl⟩)

private theorem target_owner (run : forwardTarget scope m n d = .ok r) : r.owner ∈ owners scope := by
  unfold forwardTarget at run
  repeat' first
    | (cases Except.ok.inj run; apply imported_owner; assumption)
    | obtain ⟨_,_,run⟩ := Vive.Core.Result.bind_ok run
    | split at run
    | contradiction

private def candidates (s : Scope) := (owners s).flatMap fun m => m.forwards.keys.map (memberName m.package m.name)

open Classical in
private noncomputable def remaining (s : Scope) (m : Interface) (seen : Std.HashSet String) :=
  (if m ∈ owners s then 0 else 1, (Analysis.unseen (candidates s) seen).length)

private theorem smaller (here : m.forwards[name]? = some d) (fresh : ¬seen.contains (memberName m.package m.name name))
    (path : forwardTarget scope m name d = .ok r) :
    Prod.Lex (· < ·) (· < ·) (remaining scope r.owner (seen.insert (memberName m.package m.name name)))
      (remaining scope m seen) := by
  unfold remaining
  rw [if_pos (target_owner path)]
  by_cases owner : m ∈ owners scope
  · rw [if_pos owner]
    have claimed : name ∈ m.forwards.keys := by
      simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,here]
    have key : memberName m.package m.name name ∈ candidates scope :=
      List.mem_flatMap.mpr ⟨m,owner,List.mem_map.mpr ⟨name,claimed,rfl⟩⟩
    exact .right _ (Analysis.unseen_insert_lt key fresh)
  · rw [if_neg owner]
    exact .left _ _ (by decide)

/-- Each import enters the finite module table with one more alias active.
    Completed signatures are shared by later requests. -/
def forwarded (scope : Scope) (m : Interface) (name : String) :
    StateT ExportState (Except String) Member := fun st => do
  if let some f := m.members[name]? then return (f,st)
  let key := memberName m.package m.name name
  if let some f := st.signatures[key]? then return (f,st)
  match here : m.forwards[name]? with
  | none => throw s!"{m.path}: unknown or private member {m.name}.{name}"
  | some d =>
    if busy : st.active.contains key then throw s!"{m.path}:{d.name.line}: cyclic forwarding declarations are unsupported"
    else
      match path : forwardTarget scope m name d with
      | .error e => throw e
      | .ok route =>
        have _decreases := smaller here busy path
        let (target,next) ← forwarded scope route.owner route.callee {st with active := st.active.insert key}
        let f ← forwardMember scope m d route target
        return (f,{next with active := next.active.erase key,signatures := next.signatures.insert key f})
termination_by st => remaining scope m st.active
decreasing_by exact _decreases

/-- Resolve each local forwarding against the original import scope,
    sharing the memo with later modules. -/
def closeMembers (s : Scope) (m : Interface) (state : ExportState) : Result (Interface × ExportState) := do
  let (members,next) ← m.forwards.foldM (fun (members,prior) name _ => do
    let (f,next) ← forwarded s m name prior
    return (members.insert name f,next)) (m.members,state)
  return ({m with members},next)

/-- A public forwarding has the same interface as its imported target, minus
    arguments supplied by the alias. Types keep their defining module's identity. -/
def closeExports (s : Scope) (modules : Array Interface) : Result (Scope × Array Interface) := do
  let mut result := s
  let mut closed := #[]
  let mut state : ExportState := {}
  for m in modules do
    let (m,next) ← closeMembers s m state
    state := next
    result := {result with modules := result.modules.insert m.origin m}
    closed := closed.push m
  return (result,closed)

end Vive.Surface.Package
