-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers
import Vive.ControlFlow.Forest

/-! Input groups and whole signatures share the declaration family catalog.
    Only splices impose an order on the lexical declarations. -/
namespace Vive.Source.InputGroups
open Surface
open Frame.Logical (publicKey)

abbrev Key := String × String
abbrev Captures := Std.HashMap Key Frame.CapturedSignature

structure Provider where
  path : String
  bindings : HeaderBindings
  directives : Array (Bool × Array Token)
  names : Frame.DeclarationFamilies
  locate : String → String

def provider? (file source : String) (bindings : HeaderBindings) (expansion : Option Frame.Expansion) (templates : Bool) :
    Except String (Option Provider) := do
  let bindings := expansion.elim bindings bindings.expanded
  let ctx : Headers.Context := {bindings with file := some file,locate := id,exportedOnly := true}
  let select := fun (rows : Array (Bool × Rows.Row)) (r : Rows.HeaderRow) =>
    let places := Bodies.isPlaceDeclaration r.slice
    if places || Bodies.isSignatureDeclaration r.slice || Bodies.isNamespace r.slice || Bodies.isNamespaceEnd r.slice then
      rows.push (places,r.toRow) else rows
  let mut directives := #[]
  let mut names : Frame.DeclarationFamilies := {}
  for (places,r) in Rows.foldHeaders source select #[] do
    let ts ← ctx.tokens r
    directives := directives.push (places,ts)
    let public_ := ts[0]!.text == "pub"
    unless public_ do
      unless templates && ts[0]!.text == "signature" && !Frame.Logical.isDefaults ts do continue
    let decl := ts[0]!
    let site := (expansion.bind (·.site? decl.line)).getD {number := decl.line}
    let path := site.file.getD file
    let column := site.column decl.column
    let line := site.instance?.elim site.number (·.line)
    let sourceSite? := if path == file && column == 1 && line == site.number then none else some (path,site.number,column)
    let name := ts[if public_ then 2 else 1]!.operandName.unquoted.text
    names := names.insert (publicKey name)
      {file,sourceSite?,exported := public_,firstLine := line+1,parameters := #[],body := #[],indent := 0,statements := false,arithmetic := .checked}
  let locate := fun issue => expansion.elim issue fun e => e.locateError (some file) issue
  return if names.isEmpty then none else some ⟨file,bindings,directives,names,locate⟩

structure Plan where
  key : Key
  bindings : HeaderBindings
  defaults : Frame.PlaceTypes
  tokens : Array Token
  whole : Bool
  dependencies : List (Token × Key)
  locate : String → String
  deriving Inhabited

private def dependencies (file : String) (scope : InputTemplates) (key : String → String → String)
    (ts : Array Token) : List (Token × Key) :=
  Id.run do
    let mut refs := []
    for i in [:ts.size] do
      if ts[i]!.text != "<captured>" then continue
      let n := ts[i+1]!
      if n.text.startsWith ".." then refs := (n,(file,key file n.text)) :: refs
      else
        let ref := Frame.InputKey.ofToken n
        if let some d := scope.declaration? ref then
          if d.signature?.isNone then
            refs := (n,(d.file,key (ref.1.elim file Prod.fst) (publicKey n.text))) :: refs
    return refs

/-- Local groups can contribute inputs to a public declaration. Resolve
    each against the defaults and earlier groups at its own definition. -/
def Provider.plan (p : Provider) (imports : Frame.TemplateScope) (plans : Array Plan)
    (key : String → String → String) : Except String (Array Plan) := do
  let scope : InputTemplates := {imports}
  let bindings := {p.bindings with inputs? := some scope}
  let typeName? := bindings.typeName?
  let mut plans := plans
  let mut defaults : Frame.PlaceTypes := {groups := scope.reader}
  let mut parents := []
  let mut signatures : Frame.Logical.Signatures := {}
  for (places,ts) in p.directives do
    if ts[0]!.text == "namespace" then
      parents := defaults :: parents
      defaults ← bindings.enter (Frame.GroupBoundary.at bindings.sites ts[0]!.line) defaults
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
      let tokens ← Frame.Logical.signatureHeader ⟨signatures,defaults⟩ p.path raw
      let n := raw[1]!.operandName.unquoted
      if signatures.contains n.text then failAt p.path n.toSite "S_SIGNATURE" s!"duplicate signature '{n.text}'"
      let sig := tokens.extract 2 (tokens.size-1)
      let group := Frame.Logical.InputGroup.eligible sig
      if group || public_ || p.names.contains (publicKey n.text) then
        let refs := dependencies p.path scope key tokens
        plans := plans.push ⟨(p.path,key p.path (publicKey n.text)),bindings,defaults,tokens,!group,refs,p.locate⟩
      signatures := signatures.insert n.text {tokens := if group then Frame.Logical.publicGroup n else sig}
  return plans

/-- Store the selected roles and typed dependencies. A caller can reuse the
    contract without resolving those names again in its own instance. -/
private def Plan.contract (p : Plan) (h : Frame.Logical.Header) : Except String Frame.Logical.SignatureTemplate := do
  let defaults := h.headers.defaults
  let sig := h.signature (p.tokens.extract 2 (p.tokens.size-1)) defaults.toHeaderRoles
  let roles := (sig.bind {}).toHeaderRoles
  let params := defaults.parameters
  let types := params.foldl (fun env n => env.insert n n) p.bindings.types
  let named := roles.named.map fun _ ty => p.bindings.types.capture ty
  let resolve := Frame.Logical.shadowTypes h.binders (p.bindings.typeName?.map Frame.deferred)
  let mut tokens := #[]
  let mut bound := #[]
  for i in [:sig.tokens.size] do
    let t := sig.tokens[i]!
    if i > 0 && sig.tokens[i-1]!.text == "<captured>" then
      if let some (.ok ps) := defaults.groups.at? t then
        tokens := tokens.push {t with role := .signatureInput bound.size}
        bound := bound.push ps
        continue
    -- The head can name a qualified type. Each following selector keeps its own scope.
    let name := if i > 0 && sig.tokens[i-1]!.text == "." then labelName t.operandName.text
      else (Frame.Logical.signatureAt sig.tokens i).1.text
    let value := (resolve.bind fun r => r t.toSite name).getD name
    let key ← if i > 0 && sig.tokens[i-1]!.text == "%" then do
        let lookup := (p.bindings.typeName?.bind (·.frameNames? t.toSite)).getD p.bindings.types.lookup?
        let some key := issuedFrame? lookup name | failAt p.key.1 t.toSite "S_SIGNATURE" s!"unknown frame '{name}'"
        pure key
      else pure (if value != name then value else types.captureName name name)
    tokens := tokens.push (if key == name then t else {t with role := .signatureType key})
  return {sig with tokens,bound,defaults := {roles with named}}

def Plan.capture (p : Plan) (earlier : Captures) : Except String Frame.CapturedSignature := do
  let mut groups := p.defaults.groups
  for (name,key) in p.dependencies do
    let some value := earlier[key]? |
      failAt p.key.1 p.tokens[1]!.toSite "S_SIGNATURE" s!"cyclic signature '{key.2.drop 2}' from '{key.1}'"
    let .inputs inputs := value | failAt p.key.1 name.toSite "S_SIGNATURE" "expected a nonempty signature with inputs only"
    groups := {groups with own := groups.own.insert (Frame.InputKey.ofToken name) inputs}
  let defaults := {p.defaults with groups,nominals := p.bindings.types.bindings}
  if p.whole then
    let h ← Frame.Logical.readSignature p.key.1 p.tokens defaults p.bindings.typeName?
    return .whole (← p.contract h)
  return .inputs (← Frame.Logical.publishInputs p.key.1 p.tokens defaults p.bindings.types.capture p.bindings.typeName?)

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
