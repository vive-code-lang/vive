-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Wire
import Vive.Surface.Driver.Interface
import Vive.Surface.Operations.Frame

namespace Vive.Surface.Authoring
open Lean

/-- Source coordinates count Unicode characters. ASCII uses the character offset directly;
    a Unicode file retains one translation table for all bodies and declarations in the reply. -/
structure Document where
  text : String
  starts : Array Nat
  utf8 : Array String.Pos
  deriving Inhabited

def Document.ofString (text : String) : Document := Id.run do
  let unicode := text.length != text.utf8ByteSize
  let mut starts := #[0]
  let mut utf8 : Array String.Pos := if unicode then #[0] else #[]
  let mut pos : String.Pos := 0
  let mut index := 0
  while !text.atEnd pos do
    let c := text.get pos
    pos := text.next pos
    index := index+1
    if unicode then utf8 := utf8.push pos
    if c == '\n' then starts := starts.push index
  return ⟨text,starts,utf8⟩

private def Document.atSite (d : Document) (s : Site) : String.Pos :=
  let index := d.starts[s.line-1]! + s.column-1
  if d.utf8.isEmpty then ⟨index⟩ else d.utf8[index]!

def Document.slice (d : Document) (range : Token × Token) : String :=
  d.text.extract (d.atSite range.1.toSite) ((d.atSite range.2.toSite) + range.2.text)

structure Origin where
  file : String
  publicDecl : Bool
  decl : Decl
  deriving Inhabited

structure Sources where
  moduleName : String
  documents : Std.HashMap String Document
  origins : Std.HashMap String Origin
  multiple : Bool

private def paramJson : Ty → Json
  | .host name => Json.mkObj [("host",toJson name)]
  | t => toJson t.spelling

private def literal : Expr → Json
  | .literal _ n => Driver.integerJson n
  | .boolean _ b => toJson b
  | _ => Json.null

private def parameters (f : CheckedFunction) : Array Json := Id.run do
  let mut rows := #[]
  let .function decl := f.decl.value | return f.params.map (fun (n,t) => Json.arr #[toJson n,paramJson t])
  for ((name,ty),i) in f.params.zipIdx do
    let mode := (decl.params[i]?).map (·.mode) |>.getD .value
    let pair := #[toJson name,paramJson ty]
    rows := rows.push <| Json.arr (if mode == .value then pair else pair.push (toJson mode.spelling))
  return rows

private def functionBody (f : CheckedFunction) : FunctionBody :=
  if let .function fn := f.decl.value then fn.body else .statements #[]

private def hasBody (f : CheckedFunction) := match functionBody f with
  | .signature | .provider .. => false | _ => true

private def row (s : Sources) (f : CheckedFunction) (selected : Bool) : Json := Id.run do
  let name := f.decl.name.text
  let origin := s.origins.getD name ⟨f.path,f.decl.isPublic,f.decl⟩
  let mut fields := [("parameters",toJson <| parameters f),("result",toJson f.result.spelling),
                     ("public",toJson f.decl.isPublic)]
  if s.multiple then fields := ("source",toJson origin.file)::("module_public",toJson origin.publicDecl)::fields
  if let some instantiation := f.templateOrigin then
    fields := ("template_instance",Driver.templateInstanceJson instantiation)::fields
    fields := ("body",toJson ("generated closed instance; authored body in templates." ++ instantiation.declaration))::fields
    if selected then fields := ("calls",toJson f.calls.qsort)::fields
    return Json.mkObj fields
  if let .projection .. := origin.decl.value then
    let at_ := fun t : Token => Json.mkObj [("line",toJson t.line),("column",toJson t.column),("source",toJson origin.file)]
    fields := ("binding_origin",Json.mkObj [("kind","core-projection-group"),("member",toJson name),
      ("start",at_ origin.decl.span.1),("end",at_ origin.decl.span.2)])::fields
  let body := match origin.decl.value with | .function fn => fn.body | _ => functionBody f
  match body with
  | .provider target args =>
    let target := target.text ++ (if args.isEmpty then "" else "[" ++ String.intercalate "," (args.toList.map (·.text)) ++ "]")
    fields := ("body","Core binding")::("core_target",toJson target)::fields
  | .signature => fields := ("body","Core binding")::fields
  | _ =>
    if !selected then fields := ("body",toJson ("omitted; use --expand " ++ name))::fields
    else
      fields := ("calls",toJson f.calls.qsort)::fields
      let doc := s.documents.get! origin.file
      match body with
      | .forwarding _ bindings => fields := ("body","static forwarding declaration")::
          ("declaration",toJson (doc.slice origin.decl.span))::
          ("bound_literals",toJson <| bindings.map fun (formal,value) => Json.arr #[toJson formal.text,literal value])::fields
      | _ => if let some span := origin.decl.bodySpan then fields := ("body",toJson (doc.slice span))::fields
  return Json.mkObj fields

/-- Retain one authored body, separately from all of its generated signatures.
    This does not make the original template an entry or an editable instance. -/
private def templateRow (s : Sources) (origin : Origin) (instances : Array String)
    (selected : Bool) : Except String Json := do
  let .function fn := origin.decl.value | throw "missing authored numeric template definition"
  unless !fn.typeParameters.isEmpty do throw "missing authored numeric template binder"
  let some doc := s.documents[origin.file]? | throw "missing numeric template source document"
  let some bodySpan := origin.decl.bodySpan | throw "missing authored numeric template body"
  let params ← fn.params.mapM fun p => do
    let some ty := p.type | throw "missing authored numeric template parameter type"
    pure <| Json.arr #[toJson p.name.text,toJson ty.spelling]
  let some result := fn.result | throw "missing authored numeric template result"
  let header := doc.text.extract (doc.atSite origin.decl.span.1.toSite) (doc.atSite bodySpan.1.toSite)
  return Json.mkObj [("source",toJson origin.file),("public",toJson origin.publicDecl),
    ("type_parameters",toJson (fn.typeParameters.map (·.text))),("parameters",.arr params),
    ("result",toJson result.spelling),("header",toJson header),("instances",toJson instances.qsort),
    ("body",toJson (if selected then doc.slice bodySpan else "omitted; use --dependencies"))]

private structure Selection where
  types : Std.HashSet Ty := {}
  functions : Std.HashSet String := {}
  domains : Driver.Object := []
  records : Driver.Object := []
  sums : Driver.Object := []
  resources : Driver.Object := []

private def Selection.use (x : Selection) (env : TypeEnv) (work : List Ty) : Selection := Id.run do
  let mut out := x
  let mut pending := work
  while !pending.isEmpty do
    let t := pending.head!
    pending := pending.tail
    if out.types.contains t then continue
    out := {out with types := out.types.insert t}
    match t with
    | .result a b => pending := a::b::pending
    | .hostSlice elem => pending := elem::pending
    | .named name =>
      if let some d := env.domains[name]? then
        out := {out with domains := (name,Json.arr #[Driver.integerJson d.lower, Driver.integerJson d.upper])::out.domains}
      else if let some fields := env.records[name]? then
        out := {out with records := (name, toJson (fields.map fun (n,ty) => Json.arr #[toJson n, toJson ty.spelling]))::out.records}
        pending := fields.toList.map (·.2) ++ pending
      else if let some vs := env.sums[name]? then
        out := {out with sums := (name,toJson (vs.map fun (tag,ts) => Json.arr #[toJson tag, toJson (ts.map Ty.spelling)]))::out.sums}
        pending := vs.toList.flatMap (·.2.toList) ++ pending
      else if let some finalizer := env.resources[name]? then
        let fields := [("trap_finalizer",toJson finalizer)]
        let facts := match env.pendingRoots[name]? with
          | some owner => [("role",toJson "pending duty"),("view_contract",toJson owner)] ++ fields
          | none => if finalizer.isNone then ("role",toJson "retained view")::fields else fields
        if let some owner := env.pendingRoots[name]? then pending := (.named owner)::pending
        out := {out with resources := (name,Json.mkObj facts)::out.resources}
        if let some n := finalizer then out := {out with functions := out.functions.insert n}
    | _ => pure ()
  return out

/-- Close a function's checked calls and types; retain unselected signatures without their source bodies. -/
def describe (s : Sources) (m : CheckedModule) (entry : String) (expand : Array String)
    (dependencies : Bool) : Except String (Json × Array String) := do
  let byName := Std.HashMap.ofList (m.functions.toList.map fun f => (f.decl.name.text,f))
  let mut bodies : Std.HashSet String := {}
  let mut pending := entry :: expand.toList
  let mut selection : Selection := {}
  let schemes := Std.HashMap.ofList (m.numericSchemes.toList.map fun scheme => (scheme.decl.name.text,scheme))
  let mut selectedSchemes : Std.HashSet String := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail
    if bodies.contains name || selectedSchemes.contains name then continue
    if let some scheme := schemes[name]? then
      selectedSchemes := selectedSchemes.insert name
      if let .function fn := scheme.decl.value then
        let binders := fn.typeParameters.map (·.text)
        let closed := fn.params.filterMap fun p => do
          let ref ← p.type
          if binders.contains ref.spelling then none else some (m.types.resolve ref)
        selection := selection.use m.types closed.toList
      if dependencies then pending := scheme.calls.toList.filter (fun n => byName.contains n || schemes.contains n) ++ pending
      continue
    let some f := byName[name]? | throw s!"E_ENTRY: function does not exist: {name}"
    unless hasBody f do throw s!"E_ENTRY: binding declaration has no Surface body: {name}"
    bodies := bodies.insert name
    selection := {selection with functions := (selection.functions.insert name).insertMany f.calls}
    selection := selection.use m.types (f.exprs.toList.map (·.2.type) ++ f.bindings.toList.map (·.2))
    if dependencies then pending := f.calls.toList.filter (fun n => (byName[n]?).any hasBody) ++ pending
  let mut rows := []
  let mut templates : Std.HashMap String (Array String × Bool) := {}
  for name in selectedSchemes do templates := templates.insert name (#[],true)
  let mut seen : Std.HashSet String := {}
  let mut queue := selection.functions.toList
  while !queue.isEmpty do
    let name := queue.head!
    queue := queue.tail
    if seen.contains name then continue
    let some f := byName[name]? | continue
    seen := seen.insert name
    let previous := selection.functions
    selection := selection.use m.types (f.result::f.params.toList.map (·.2))
    if selection.functions.size > previous.size then
      queue := selection.functions.toList.filter (!previous.contains ·) ++ queue
    if let some instantiation := f.templateOrigin then
      let previous := templates.getD instantiation.declaration (#[],false)
      templates := templates.insert instantiation.declaration
        (previous.1.push name,previous.2 || bodies.contains name)
    rows := (name,row s f (bodies.contains name))::rows
  let mut templateRows := []
  for (name,(instances,selected)) in templates do
    let some origin := s.origins[name]? | throw s!"missing authored template origin for {name}"
    let row ← templateRow s origin instances selected
    let row := if schemes.contains name then row.setObjVal! "checking" (toJson "per-closed-instance") else row
    templateRows := (name,row)::templateRows
  let boundary := Json.mkObj [("signatures","not behavior summaries"),("custody","no flow-sensitive obligation map"),
    ("core_admission","not-run"),("revision","source bytes only; compiler and libraries unbound")]
  let mut fields := [("module",toJson s.moduleName),("entry",toJson entry),("domains",Json.mkObj selection.domains),
    ("sums",Json.mkObj selection.sums),("resources",Json.mkObj selection.resources),("functions",Json.mkObj rows),
    ("callers",toJson ((m.functions.filter fun f => f.calls.contains entry).map (·.decl.name.text) |>.qsort)),
    ("omitted_functions",toJson (m.functions.size-seen.size)),("boundaries",boundary)]
  unless templateRows.isEmpty do fields := ("templates",Json.mkObj templateRows)::fields
  unless selection.records.isEmpty do fields := ("records",Json.mkObj selection.records)::fields
  let hostRoots := selection.types.toList.filterMap fun t => match t with | .host n => some n | _ => none
  return (Json.mkObj fields,hostRoots.toArray)

end Vive.Surface.Authoring

namespace Vive.Surface.Authoring
open Lean

/-- A source-only view of operation contracts, preserving the separately selected authority. -/
def operationContext (s : Sources) (units : Operations.Units) (entry : String) (expand : Array String) :
    Except String Json := do
  let selected := (#[entry] ++ expand).foldl (fun (names : Std.HashSet String) n => names.insert n) {}
  let mut rows := []
  for name in selected do
    let some u := units.members.find? (·.name.text == name) | throw s!"E_ENTRY: operation unit does not exist: {name}"
    let mut r ← units.contract name
    let origin := s.origins.get! name
    let bodyDesc ← match origin.decl.value with
      | .function fn => match fn.body with
        | .operation _ => do
          r := r.setObjVal! "declaration" (toJson ((s.documents.get! origin.file).slice origin.decl.span))
          pure (if u.locations.isSome then "private lexical operation continuations" else "private operation continuations")
        | _ => pure "static private Core forwarding"
      | _ => pure "static private Core forwarding"
    r := r.setObjVal! "body" (toJson bodyDesc)
    if let some locations := u.locations then r := r.setObjVal! "locations" locations
    rows := (name,r)::rows
  return Json.mkObj [("module",toJson s.moduleName),("entry",toJson entry),("functions",Json.mkObj rows),
    ("callers",Json.arr #[]),("omitted_functions",toJson (units.members.size-selected.size)),
    ("boundaries",Json.mkObj [("signatures","complete ordinary exit roles, not behavior summaries"),
     ("custody","exact declared anchors and branch roles; no runtime event authentication"),
     ("core_admission","not-run"),("revision","source bytes only; compiler and libraries unbound")])]

end Vive.Surface.Authoring
