-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Fresh
import Vive.Frontend.Header
import Vive.Source.Targets
import Vive.Source.Module.Binding
import Vive.Surface.Driver.SignatureJson
import Vive.Surface.Driver.Origins

namespace Vive.Surface.Driver
open Lean Frame

private def modeName : CallMode → String
  | .read => "read"
  | .frame => "frame"
  | mode => mode.parameter

private abbrev Paths := Std.HashMap String (List String)

private def arguments (c : Callable) (paths : Paths) (defaults : Std.HashMap String Int) : List String := Id.run do
  let mut args : Array String := #[]
  for f in c.inputs do
    if defaults.contains f.name then break
    if let some (root :: _) := paths[f.name]? then
      let group := ".." ++ root
      if args.back? != some group then args := args.push group
    else
      let mode := (c.mode f).argument
      args := args.push (if mode.isEmpty then f.name else mode ++ " " ++ f.name)
  return args.toList

private def displayPlace (text : String) := (text.dropPrefix? anonymousResult).elim text Substring.toString

private def spelling (paths : Paths) (name : String) : String :=
  match paths[name]? with
  | some path => ".".intercalate path
  | none => displayPlace name

private def display (paths : Paths) (name ty : String) :=
  (spelling paths name, if paths.isEmpty then ty else mapAnchors ty (spelling paths))

private def slot (paths : Paths) (f : Source.Formal) :=
  display paths f.name (f.type.getD "?")

private def entryText (physical : Bool) : Source.Field → String
  | .slot f =>
    let mode := if f.byValue then "val " else if physical && f.mode == .read then "read " else ""
    mode ++ displayPlace f.name ++
      (if f.live then "" else "?") ++ (f.type.map (":" ++ ·) |>.getD "")
  | .group n | .capability n => n

private def templates (target : String) (c : Callable) (paths : Paths) (defaults : Std.HashMap String Int) :
    List (String × String) := Id.run do
  let name := if c.typeParams.isEmpty then target
    else target ++ "<" ++ String.intercalate "," c.typeParams ++ ">"
  let call := fun args => name ++ "(" ++ String.intercalate ", " args ++ ")"
  let hasGroup := c.frame.entry.any (· matches .group _)
  let fresh := if c.frame.ok.fields.contains anonymousResult then
    let root := fun n => (paths[n]?.bind List.head?).getD n
    Identifier.fresh (.ofList (c.frame.formals.map fun f => (root f.name,()))) '_' "result"
  else ""
  let destination := fun (f : Source.Formal) => if f.name == anonymousResult then fresh else spelling paths f.name
  let operands := c.frame.entry.filterMap fun
    | .slot f => if hasGroup then none else some (destination f)
    | .capability grant => some grant
    | .group _ => none
  let explicit := ("explicit", "invoke " ++ call operands ++ " else refused")
  unless c.frame.entry.all (· matches .slot _) do return [explicit]
  let expr := call (arguments c paths defaults)
  let outputs := c.successResults.map destination
  if outputs.isEmpty then return [("statement",expr),explicit]
  return [("binding",String.intercalate ", " outputs ++ " = " ++ expr),explicit]

/-- Inspect the declared types even when displaying a closed instance. -/
private def shownOrigins (scope : Callables) (target : String) (c : Callable) : Callable := Id.run do
  if c.frame.logical.isNone then return c
  let d := if target.contains '<' then (scope.find? (Source.Targets.name target)).getD c else c
  let .ok aliases := scope.aliasScope.elim (pure {}) (·.get) | return c
  let .ok args := d.frame.formals.mapM (Frontend.Header.argument aliases.resolve d.typeParams "" d.frame {}) | return c
  let inferred := inferredLoanTypes c.frame (Frontend.Header.resultOrigins d.frame args)
  if inferred.isEmpty then return c
  let types := Std.HashMap.ofList (inferred.map fun (f,t) => (f.name,t))
  let entry := c.frame.entry.map fun
    | .slot f => Source.Field.slot {f with type := types[f.name]? <|> f.type}
    | other => other
  return {c with frame := {c.frame with entry}}

def frameSignatureInfo (scope : Callables) (target : String) (c : Callable) : SignatureInfo :=
  let orig := c.origin
  let private_ := orig.words.head? == some "private"
  let words := if private_ then orig.words.drop 1 else orig.words
  let c := if c.frame.openReceiver?.isSome || words.head? == some "proc" then shownOrigins scope target c else c
  let paths : Paths := .ofList ((c.frame.logical.bind (·.inputPaths?)).getD [])
  let defaults := Std.HashMap.ofList ((c.frame.logical.bind (·.defaults?)).getD [])
  { name := target
    kind := if words.head? == some "foreign" then "foreign" else if c.logical then "logical" else "physical"
    scope := if scope.own.contains (Source.Targets.name target) then "local" else "imported"
    public_ := !private_
    file := orig.file.getD "<source>"
    line := orig.number, column := orig.column
    typeParams := c.typeParams
    parameters := c.inputs.map fun f =>
      let (name,ty) := slot paths f
      ⟨name,ty,modeName (c.mode f),defaults[f.name]?⟩
    success := c.successResults.map (slot paths)
    failure := c.failureResults.map (slot paths)
    calls := templates target c paths defaults
    frame := some ⟨c.frame.entry.map (entryText (!c.logical)),(c.frame.exitFields c.frame.ok).map displayPlace,c.frame.exitFields c.frame.err⟩ }

private def templateParameter (f : TemplateFormal) : Json :=
  Json.mkObj <| ("name", toJson f.key) :: match f.input with
    | .text => []
    | .capture ty => [("type",toJson (ty.elim "expr" Subtype.val))]
    | .fallback value => [("default",toJson value)]

private def groupParameters (inputs : PublishedInputs) : Array Json :=
  let schema := (⟨inputs.val, [], []⟩ : Logical.Ports).schema {}
  let paths : Paths := .ofList ((Logical.Schema.inputPaths? inputs.val).getD [])
  inputs.val.toArray.map fun p =>
    let (name,ty) := display paths p.name (schema.annotation p)
    let param : SignatureParameter := ⟨name,ty,if p.mode == "" then "read" else p.mode,p.defaultValue?⟩
    match p.opening?.map PlaceBinding.names with
    | some (.fields xs) => param.report.setObjVal! "opens" (toJson xs)
    | _ => param.report

private def templateReport (scope name : String) (f : DeclarationFamily) : Json :=
  let (file,line,column) := f.declarationSite
  let (kind,form,call,params) := match f.inputs? with
    | some inputs => ("signature","splice",Logical.publicKey name,groupParameters inputs)
    | none =>
      let (kind, form) := if f.statements then ("fragment", "expand") else ("family", "instantiate")
      let args : List String := (f.parameters.toList.takeWhile (!DeclarationFamily.optional ·)).map fun (p : TemplateFormal) => Family.unbraced p.key
      (kind,form," ".intercalate (form :: name :: args),f.parameters.map templateParameter)
  Json.mkObj [
    ("name",name), ("kind",kind), ("scope",scope),
    ("declaration",Json.mkObj [("file",file),("line",toJson line),("column",toJson column)]),
    ("parameters",.arr params),
    ("requires_body",toJson (f.statements && f.body.any Collection.bodyMarker)),
    ("calls",.arr #[Json.mkObj [("form",form),("text",call)]])]

/-- The shared index includes the file's own definitions. They shadow imports
    during expansion. Let the usual lexical lookup choose among the rest. -/
private def visibleTemplates (scope : TemplateScope) (path : String) (only : Option String) :
    List (String × DeclarationFamily) :=
  let candidates := scope.published.candidates.get
  let names := if let some name := only then [name] else candidates.keys
  names.filterMap fun name => do
    let local? := (candidates.getD name []).find? (·.file == path)
    let f ← local? <|> scope.lookup? name
    guard (!f.assembly)
    return (← Source.templateName? name f,f)

def withTemplates (report : Json) (forms : List (String × DeclarationFamily))
    (scope : DeclarationFamily → String) : Json :=
  if forms.isEmpty then report else
    let ordered := forms.mergeSort (·.1 ≤ ·.1)
    let rows := ordered.toArray.map fun (name,f) => templateReport (scope f) name f
    report.setObjVal! "templates" (.arr rows)

def frameSignatures (files : Source.Files) (only : Option String) : Except String Json := do
  let (path,_) :: _ := files.texts | throw "missing entry module"
  let env ← files.authoringScope path
  let scope := env.calls
  let imports := env.templates
  let groups := env.inputTemplates
  let forms := visibleTemplates imports path only ++ visibleTemplates groups path (only.map Logical.publicKey)
  let infos ← match only with
    | none => pure <| scope.toList.toArray.map fun (name,c) => frameSignatureInfo scope name c
    | some target => do
      if let some c ← scope.lookup target then
        pure #[frameSignatureInfo scope target c]
      else if !forms.isEmpty then pure #[]
      else if let some why := scope.privateReason? (Source.Targets.name target) then
        failAt path (Site.atPosition 1 1) "S_VISIBILITY" why
      else if (imports.published.providers target).length > 1 then
        failAt path (Site.atPosition 1 1) "S_SIGNATURE" (imports.unknown target)
      else if let some (.error issue) := env.inputs?.bind (·.lookup target) then
        failAt path (Site.atPosition 1 1) "S_SIGNATURE" issue
      else pure #[]
  let report ← signatureReport path (if forms.isEmpty then only else none) infos
  return withTemplates report forms fun f => if f.file == path then "local" else "imported"

end Vive.Surface.Driver
