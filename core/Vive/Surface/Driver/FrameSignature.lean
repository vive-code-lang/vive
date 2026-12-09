-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Fresh
import Vive.Frontend.Header
import Vive.Source.Targets
import Vive.Source.Module
import Vive.Surface.Driver.SignatureJson

namespace Vive.Surface.Driver
open Lean Frame

private def modeName : CallMode → String
  | .read => "read"
  | .frame => "frame"
  | mode => mode.parameter

private abbrev Paths := Std.HashMap String (List String)

private def arguments (c : Callable) (paths : Paths) : List String := Id.run do
  let mut args : Array String := #[]
  for f in c.inputs do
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

private def slot (paths : Paths) (f : Source.Formal) :=
  let ty := f.type.getD "?"
  (spelling paths f.name, if paths.isEmpty then ty else mapAnchors ty (spelling paths))

private def entryText : Source.Field → String
  | .slot f =>
    (if f.byValue then "val " else "") ++ displayPlace f.name ++
      (if f.live then "" else "?") ++ (f.type.map (":" ++ ·) |>.getD "")
  | .group n | .capability n => n

private def templates (target : String) (c : Callable) (paths : Paths) : List (String × String) := Id.run do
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
  let expr := call (arguments c paths)
  let outputs := c.successResults.map destination
  if outputs.isEmpty then return [("statement",expr),explicit]
  return [("binding",String.intercalate ", " outputs ++ " = " ++ expr),explicit]

/-- Inspect the declared types even when displaying a closed instance. -/
private def shownOrigins (scope : Callables) (target : String) (c : Callable) : Callable := Id.run do
  if c.frame.logical.isNone then return c
  let d := if target.contains '<' then (scope.find? (Source.Targets.name target)).getD c else c
  let .ok aliases := scope.aliasScope.elim (pure {}) (·.get) | return c
  let .ok args := d.frame.formals.mapM (Frontend.Header.argument aliases.resolve d.typeParams "" d.frame {}) | return c
  let roots := Std.HashMap.ofList ((Frontend.Header.resultOrigins d.frame args).filterMap fun f => f.exactRoot?.map (f.name,·))
  if roots.isEmpty then return c
  let entry := c.frame.entry.map fun
    | .slot f => match roots[f.name]? with
      | some n => Source.Field.slot {f with type := f.type.map fun t => if t.contains '@' then t else t ++ "@" ++ n}
      | none => .slot f
    | other => other
  return {c with frame := {c.frame with entry}}

def frameSignatureInfo (scope : Callables) (target : String) (c : Callable) : SignatureInfo :=
  let orig := c.origin
  let private_ := orig.words.head? == some "private"
  let words := if private_ then orig.words.drop 1 else orig.words
  let c := if c.frame.openReceiver?.isSome || words.head? == some "proc" then shownOrigins scope target c else c
  let paths : Paths := .ofList ((c.frame.logical.bind (·.inputPaths?)).getD [])
  { name := target
    kind := if words.head? == some "foreign" then "foreign" else if c.logical then "logical" else "physical"
    scope := if scope.own.contains (Source.Targets.name target) then "local" else "imported"
    public_ := !private_
    file := orig.file.getD "<source>"
    line := orig.number, column := orig.column
    typeParams := c.typeParams
    parameters := c.inputs.map fun f =>
      let (name,ty) := slot paths f
      (name,ty,modeName (c.mode f))
    success := c.successResults.map (slot paths)
    failure := c.failureResults.map (slot paths)
    calls := templates target c paths
    frame := some ⟨c.frame.entry.map entryText,(c.frame.exitFields c.frame.ok).map displayPlace,c.frame.exitFields c.frame.err⟩ }

private def templateParameter (f : TemplateFormal) : Json :=
  Json.mkObj <| ("name", toJson f.key) :: match f.input with
    | .text => []
    | .capture ty => [("type",toJson (ty.elim "expr" Subtype.val))]
    | .fallback value => [("default",toJson value)]

private def templateReport (path name : String) (f : DeclarationFamily) : Json :=
  let (kind, form) := if f.statements then ("fragment", "expand") else ("family", "instantiate")
  let args := (f.parameters.toList.takeWhile (!DeclarationFamily.optional ·)).map fun p => Family.unbraced p.key
  let call := String.intercalate " " (form :: name :: args)
  Json.mkObj [
    ("name",name), ("kind",kind), ("scope",if f.file == path then "local" else "imported"),
    ("declaration",Json.mkObj [("file",f.file),("line",toJson (f.firstLine - 1)),("column",1)]),
    ("parameters",.arr (f.parameters.map templateParameter)),
    ("requires_body",toJson (f.statements && f.body.any Collection.bodyMarker)),
    ("calls",.arr #[Json.mkObj [("form",form),("text",call)]])]

/-- The shared index includes the file's own definitions. They shadow imports
    during expansion. Let the usual lexical lookup choose among the rest. -/
private def templateReports (scope : TemplateScope) (path : String) (only : Option String) : Array Json := Id.run do
  let candidates := scope.published.candidates.get
  let names := if let some name := only then [name] else candidates.keys.mergeSort (· ≤ ·)
  let mut reports := #[]
  for name in names do
    let local? := (candidates.getD name []).find? (·.file == path)
    if let some f := local? <|> scope.lookup? name then
      if !f.assembly then reports := reports.push (templateReport path name f)
  return reports

def frameSignatures (files : Source.Files) (only : Option String) : Except String Json := do
  let (path,_) :: _ := files.texts | throw "missing entry module"
  let scope ← files.callScope path
  let imports := (files.frameImports.getD path {}).templates
  let forms := templateReports imports path only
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
      else pure #[]
  if forms.isEmpty then return ← signatureReport path only infos
  return (← signatureReport path none infos).setObjVal! "templates" (.arr forms)

end Vive.Surface.Driver
