-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Authoring.Query
import Vive.Surface.Document
import Vive.Surface.Driver.Wire
import Vive.Surface.Driver.Interface
import Vive.Surface.Operations.Frame

namespace Vive.Surface.Authoring
open Lean

structure Origin where
  file : String
  publicDecl : Bool
  decl : Decl
  deriving Inhabited

structure Sources where
  moduleName : String
  document? : String → Option Document := fun _ => none
  origin? : String → Option Origin := fun _ => none
  multiple : Bool := false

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

private def row (s : Sources) (env : TypeEnv) (f : CheckedFunction) (selected : Bool) : Json := Id.run do
  let name := f.decl.name.text
  let origin := (s.origin? name).getD ⟨f.path,f.decl.isPublic,f.decl⟩
  let mut fields := [("parameters",toJson <| parameters f),("result",toJson f.result.spelling),
                     ("public",toJson f.decl.isPublic)] ++ Driver.originFields env f
  unless f.effects.isEmpty do fields := ("effects",toJson f.effects)::fields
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
      let doc := (s.document? origin.file).get!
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
  let some doc := s.document? origin.file | throw "missing numeric template source document"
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
      if let some d := env.domain (.named name) then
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

private inductive Member where
  | value (f : CheckedFunction)
  | scheme (s : NumericScheme)
  | frame (f : FrameMember)

/-- A projection supplies types to a value caller. Its body and callees
    belong to the original place procedure, even through an import alias. -/
private def valueBodies (m : CheckedModule) (frames : CheckedFrames) : CheckedModule :=
  let functions := m.functions.filterMap fun f =>
    if f.decl.value matches .function {body := .framed ..,..} then none
    else some {f with calls := f.calls.map frames.selector}
  let numericSchemes := m.numericSchemes.map fun f => {f with calls := f.calls.map frames.selector}
  {m with functions, numericSchemes}

/-- Select bodies across the value and frame call graphs, keeping each
    declaration's own input, result and failure contracts. -/
def describe (s : Sources) (m : CheckedModule) (q : ContextQuery) (frames? : Option CheckedFrames := none) :
    Except String (Json × Array String) := do
  let m := if let some frames := frames? then valueBodies m frames else m
  let frames := (frames?.map (·.members)).getD {}
  let byName := Std.HashMap.ofList (m.functions.toList.map fun f => (f.decl.name.text,f))
  let schemes := Std.HashMap.ofList (m.numericSchemes.toList.map fun scheme => (scheme.decl.name.text,scheme))
  let lookup := fun name => do
    if let some f := frames[name]? then return Member.frame f
    if let some scheme := schemes[name]? then return Member.scheme scheme
    let some f := byName[name]? |
      throw s!"E_ENTRY: {if frames?.isSome then "procedure" else "function"} does not exist: {name}"
    unless hasBody f do throw s!"E_ENTRY: binding declaration has no Surface body: {name}"
    return Member.value f
  let bodies ← q.select lookup fun
    | .frame f => f.calls.toList
    | .scheme scheme => scheme.calls.toList.filter (fun n => byName.contains n || schemes.contains n || frames.contains n)
    | .value f => f.calls.toList.filter (fun n => (byName[n]?).any hasBody || frames.contains n)
  let framed := frames.contains q.entry
  let boundaries : Driver.Object := if framed then
      [("core_admission","checked"),("calls","direct checked targets")]
    else [("signatures","not behavior summaries"),("custody","no flow-sensitive obligation map"),
      ("core_admission",if frames?.isSome then "checked" else "not-run")]
  unless q.structured do return (q.description s.moduleName boundaries,#[])
  let mut selection : Selection := {}
  let mut templates : Std.HashMap String (Array String × Bool) := {}
  for name in bodies do
    if let some f := frames[name]? then
      selection := {selection with functions := (selection.functions.insert name).insertMany f.calls}
      continue
    if let some scheme := schemes[name]? then
      templates := templates.insert name (#[],true)
      if let .function fn := scheme.decl.value then
        let binders := fn.typeParameters.map (·.text)
        let closed := fn.params.filterMap fun p => do
          let ref ← p.type
          if binders.contains ref.spelling then none else some (m.types.resolve ref)
        selection := selection.use m.types closed.toList
      continue
    let f := byName[name]!
    selection := {selection with functions := (selection.functions.insert name).insertMany f.calls}
    selection := selection.use m.types (f.exprs.toList.map (·.2.type) ++ f.bindings.toList.map (·.2))
  let mut rows := []
  let mut families : Std.HashMap String Json := {}
  let mut seen : Std.HashSet String := {}
  let mut queue := selection.functions.toList
  while !queue.isEmpty do
    let name := queue.head!
    queue := queue.tail
    if seen.contains name then continue
    if let some f := frames[name]? then
      seen := seen.insert name
      let rendered ← f.render (bodies.contains name)
      if let some (key,family) := rendered.family? then
        unless families.contains key do families := families.insert key family.get
      rows := (name,rendered.row)::rows
      continue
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
    rows := (name,row s m.types f (bodies.contains name))::rows
  let mut templateRows := []
  for (name,(instances,selected)) in templates do
    let some origin := s.origin? name | throw s!"missing authored template origin for {name}"
    let row ← templateRow s origin instances selected
    let row := if schemes.contains name then row.setObjVal! "checking" (toJson "per-closed-instance") else row
    templateRows := (name,row)::templateRows
  let mut callers := (m.functions.filter fun f => f.calls.contains q.entry).map (·.decl.name.text)
  for (name,f) in frames do
    if f.calls.contains q.entry then callers := callers.push name
  let mut fields := [("functions",Json.mkObj rows),("callers",toJson callers.qsort),
    ("omitted_functions",toJson (m.functions.size+frames.size-seen.size))]
  if !framed || !selection.types.isEmpty then
    fields := [("domains",Json.mkObj selection.domains),("sums",Json.mkObj selection.sums),
      ("resources",Json.mkObj selection.resources)] ++ fields
  unless families.isEmpty do fields := ("families",Json.mkObj families.toList)::fields
  unless templateRows.isEmpty do fields := ("templates",Json.mkObj templateRows)::fields
  unless selection.records.isEmpty do fields := ("records",Json.mkObj selection.records)::fields
  let hostRoots := selection.types.toList.filterMap fun t => match t with | .host n => some n | _ => none
  return (q.description s.moduleName boundaries fields,hostRoots.toArray)

/-- Render operation facts once, including every contract when source is requested. -/
def operationContext (s : Sources) (units : Operations.Units) (q : ContextQuery) :
    Except String (Json × Json) := do
  let selected ← q.select (fun name => do
    unless units.members.any (·.name.text == name) do
      throw s!"E_ENTRY: operation unit does not exist: {name}") (fun _ => [])
  let mut rows := []
  let mut all := []
  for u in units.members do
    let name := u.name.text
    let picked := q.structured && selected.contains name
    unless picked || q.fullSource do continue
    let mut r ← units.contract name
    let origin := (s.origin? name).get!
    let bodyDesc ← match origin.decl.value with
      | .function fn => match fn.body with
        | .operation _ => do
          r := r.setObjVal! "declaration" (toJson ((s.document? origin.file).get!.slice origin.decl.span))
          pure (if u.locations.isSome then "private lexical operation continuations" else "private operation continuations")
        | _ => pure "static private Core forwarding"
      | _ => pure "static private Core forwarding"
    r := r.setObjVal! "body" (toJson bodyDesc)
    if let some locations := u.locations then r := r.setObjVal! "locations" locations
    if picked then rows := (name,r)::rows
    if q.fullSource then all := (name,r)::all
  let boundaries : Driver.Object := [("signatures","complete ordinary exit roles, not behavior summaries"),
    ("custody","exact declared anchors and branch roles; no runtime event authentication"),("core_admission","not-run")]
  let fields := if q.structured then [("functions",Json.mkObj rows),("callers",Json.arr #[]),
    ("omitted_functions",toJson (units.members.size-selected.size))] else []
  let full := if q.fullSource then Json.mkObj [("operation_contracts",Json.mkObj all),
    ("omitted_functions",toJson 0)] else Json.mkObj []
  return (q.description s.moduleName boundaries fields,full)

end Vive.Surface.Authoring
