-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers
import Vive.ControlFlow.Forest

/-! Public input groups use declaration family visibility and archive slots.
    The plan for each group contains its lexical defaults and references to
    specific declarations. Only these references impose a dependency order. -/
namespace Vive.Source.InputGroups
open Surface
open Frame.Logical (publicKey)

abbrev Key := String × String
abbrev Captures := Std.HashMap Key Frame.PublishedInputs

structure Provider where
  path : String
  bindings : HeaderBindings
  directives : Array (Bool × Array Token)
  names : Frame.DeclarationFamilies
  locate : String → String

def publicHead (s : Substring) := RowHead.begins s ["pub","signature"]

def provider? (file source : String) (bindings : HeaderBindings) (expansion : Option Frame.Expansion) :
    Except String (Option Provider) := do
  let bindings := expansion.elim bindings bindings.expanded
  let ctx : Headers.Context := {bindings with file := some file,locate := id,exportedOnly := true}
  let select := fun (rows : Array (Bool × Rows.Row)) (r : Rows.Row) =>
    let places := Bodies.isPlaceDeclaration r.slice
    if places || Bodies.isSignatureDeclaration r.slice || Bodies.isNamespace r.slice || Bodies.isNamespaceEnd r.slice then
      rows.push (places,r) else rows
  let mut directives := #[]
  let mut names : Frame.DeclarationFamilies := {}
  for (places,r) in Rows.foldHeaders source select #[] do
    let ts ← ctx.tokens r
    directives := directives.push (places,ts)
    unless ts[0]!.text == "pub" do continue
    let decl := ts[0]!
    let site := (expansion.bind (·.site? decl.line)).getD {number := decl.line}
    let path := site.file.getD file
    let column := site.column decl.column
    let line := site.instance?.getD site.number
    let sourceSite? := if path == file && column == 1 && line == site.number then none else some (path,site.number,column)
    names := names.insert (publicKey ts[2]!.text)
      {file,sourceSite?,exported := true,firstLine := line+1,parameters := #[],body := #[],indent := 0,statements := false,arithmetic := .checked}
  let locate := fun issue => expansion.elim issue fun e => e.locateError (some file) issue
  return if names.isEmpty then none else some ⟨file,bindings,directives,names,locate⟩

structure Plan where
  key : Key
  bindings : HeaderBindings
  defaults : Frame.PlaceTypes
  tokens : Array Token
  dependencies : List (String × Key)
  locate : String → String
  deriving Inhabited

private def dependencies (file : String) (imports : Frame.TemplateScope) (key : String → String) (ts : Array Token) : List (String × Key) :=
  Id.run do
    let mut refs := []
    for i in [:ts.size] do
      if ts[i]!.text != "<captured>" then continue
      let n := ts[i+1]!.text
      if n.startsWith ".." then refs := (n,(file,key n)) :: refs
      else if let some d := imports.lookup? (publicKey n) then
        if d.inputs?.isNone then refs := (n,(d.file,key (publicKey n))) :: refs
    return refs

/-- Local groups can contribute inputs to a public declaration. Resolve
    each against the defaults and earlier groups at its own definition. -/
def Provider.plan (p : Provider) (imports : Frame.TemplateScope) (plans : Array Plan)
    (key : String → String) : Except String (Array Plan) := do
  let typeName? := p.bindings.typeName?
  let mut plans := plans
  let mut defaults : Frame.PlaceTypes := {groups := InputTemplates.reader {imports}}
  let mut parents := []
  let mut signatures : Frame.Logical.Signatures := {}
  for (places,ts) in p.directives do
    if ts[0]!.text == "namespace" then
      parents := defaults :: parents
      defaults ← p.bindings.enter (Frame.GroupBoundary.at p.bindings.sites ts[0]!.line) defaults
    else if ts[0]!.text == "end" then
      let parent :: rest := parents | failAt p.path ts[0]!.toSite "S_SYNTAX" "dedent to end a namespace"
      defaults := parent
      parents := rest
    else if places then
      defaults := (← Pass.finish (Frame.Logical.placeDefaults defaults) {path := p.path,tokens := ts,typeName?}).1
    else if Frame.Logical.isDefaults ts then
      defaults := (← Pass.finish (Frame.Logical.signatureDefaults defaults) {path := p.path,tokens := ts,typeName?}).1
    else
      let public_ := ts[0]!.text == "pub"
      let raw := if public_ then ts.eraseIdx! 0 else ts
      let written ← Frame.Logical.InputGroup.expand p.path signatures defaults raw
      let tokens ← Frame.Logical.signatureHeader p.path written
      let n := raw[1]!
      if signatures.contains n.text then failAt p.path n.toSite "S_SIGNATURE" s!"duplicate signature '{n.text}'"
      let sig := tokens.extract 2 (tokens.size-1)
      if public_ || Frame.Logical.InputGroup.eligible sig then
        plans := plans.push ⟨(p.path,key (publicKey n.text)),p.bindings,defaults,tokens,dependencies p.path imports key tokens,p.locate⟩
        signatures := signatures.insert n.text {tokens := Frame.Logical.publicGroup n}
      else signatures := signatures.insert n.text {tokens := sig}
  return plans

def Plan.capture (p : Plan) (earlier : Captures) : Except String Frame.PublishedInputs := do
  let mut groups := p.defaults.groups
  for (name,key) in p.dependencies do
    let some inputs := earlier[key]? |
      failAt p.key.1 p.tokens[1]!.toSite "S_SIGNATURE" s!"cyclic signature '{key.2.drop 2}' from '{key.1}'"
    groups := {groups with own := groups.own.insert name inputs}
  Frame.Logical.publishInputs p.key.1 p.tokens {p.defaults with groups} p.bindings.types.resolve p.bindings.typeName?

def resolve (plans : Array Plan) : Except String Captures := do
  let ids := Std.HashMap.ofList (plans.toList.map (·.key)).zipIdx
  let edges := plans.map fun p => p.dependencies.map fun (_,key) => ids[key]!
  let mut results := {}
  for component in (ControlFlow.components? edges).get! do
    for i in component do
      let p := plans[i]!
      let inputs ← (p.capture results).mapError p.locate
      results := results.insert p.key inputs
  return results

end Vive.Source.InputGroups
