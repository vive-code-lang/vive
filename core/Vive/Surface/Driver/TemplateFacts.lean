-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Source.Rows.Tokens
import Vive.Surface.Driver.CallJson
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Frame.Family.Named
import Vive.Surface.Frame.Family.Render
import Vive.Surface.Frame.Family.StaticWord

namespace Vive.Surface.Driver
open Lean

private def roleFacts (r : Frame.PlaceTypes) (spell : String → String) : Json :=
  let named := r.named.toList.map fun (name,ty) =>
    let row := Json.mkObj <| [("type",toJson (spell ty)),("edit",toJson (r.editInputs.contains name))] ++
      Json.opt "local" (r.forBody.named[name]?.map spell)
    (name,reportOpening row r.inputOpenings[name]?)
  Json.mkObj <| Json.opt "default" (r.defaultType.map spell) ++ [("named",Json.mkObj named)]

/-- A default can mix fixed code reads with caller-supplied terms.
    Resolve each literal read in the same catalog used during expansion. -/
private def defaultConstants (f : Frame.DeclarationFamily) (b : Source.HeaderBindings)
    (selected : String → Bool := fun _ => true) : List (String × Json) := Id.run do
  let mut items := []
  for i in [:f.parameters.size] do
    let some text := f.parameters[i]!.default? | continue
    unless selected f.parameters[i]!.key do continue
    unless text.contains ':' || text.contains '.' do continue
    let .ok ts := lex f.file text f.firstLine | continue
    let earlier := f.parameters.extract 0 i
    let codes := b.books f.file
    for j in [:ts.size] do
      if j > 0 && [".","::"].contains ts[j-1]!.text then continue
      let first := ts[j]!
      if earlier.any (·.key == first.text) then continue
      let extra ← match Frame.Codes.codeAt? first.text ts j codes with
        | some label => pure label.extra
        | none =>
          let (name,n) := Frame.Logical.signatureAt ts j
          unless name.text.endsWith ".len" do continue
          pure n
      let term := ts.extract j (j+1+extra)
      let .ok value := Frame.StaticWord.named {codes := .pure (.ok codes)} f.file term first.toSite | continue
      items := (String.join (term.toList.map (·.text)),integerJson value.number) :: items
  return items

/-- Let ordinary header substitution select whole signatures and input
    splices. Each selected name stands for a group marker during review. -/
private def headerGroups (path : String) (ts : Array Token) (issuer : Frame.IssuedSignatures) : Array Token := Id.run do
  let .ok h := Frame.Logical.prepareHeader path ts | return #[]
  let .ok header := Frame.Logical.substitute path h.tokens {} {issuer? := some issuer} "" | return #[]
  let mut names := #[]
  for i in [:header.size] do
    if header[i]!.text == "<captured>" then names := names.push header[i+1]!
  return names

private abbrev Origin := String × Nat
private abbrev Captured := Std.HashMap String (Option (Origin × String))

private structure Reads where
  visited : Std.HashSet (Origin × List (String × Option (Origin × String)) × List String) := {}
  defaults : Std.HashMap (Origin × List String) Json := {}
  signatures : Array Frame.DeclarationFamily := #[]
  types : List String := []
  expansions : Array Json := #[]

/-- Report only defaults supplied by this expansion. Two helpers can
    read the same spelling in different code catalogs. -/
private def expansionDefaults (f : Frame.DeclarationFamily) (b : Source.HeaderBindings)
    (omitted : List String) : Option Json := do
  let scope := b.inputs?.getD {}
  let args := f.parameters.toList.zipIdx.filterMap fun (p,i) => do
    guard (omitted.contains p.key)
    let text ← p.default?
    -- A signature's shape already follows the generated header.
    guard (p.input.captured || (scope.before f.definitionId text).isNone)
    return (i,text)
  guard (!args.isEmpty)
  let codes := defaultConstants f b omitted.contains
  return Json.mkObj <| [("defaults",toJson args)] ++
    if codes.isEmpty then [] else [("constants",Json.mkObj codes)]

private def fixedName (origin : Origin) (args : Captured) (name : String) :=
  let root := name.takeWhile (· != '.')
  (args.getD root (some (origin,root))).map fun (site,n) => (site,n ++ name.drop root.length)

/-- A generated worker can name an earlier private type directly or use
    a syntax default as its annotation. Its own type parameters shadow both. -/
private def annotationTypes (f : Frame.DeclarationFamily) (owner : Frame.TypeNames) (passed : Captured)
    (providers : String → Frame.TypeNames) (types : List String) (binder := "")
    (issued : Thunk (Array String) := .pure #[]) : List String := Id.run do
  let names := owner.shadow binder
  let bound := fun n => (names.nominal? n).toList
  let mut args : Std.HashMap String (List String) := {}
  for p in f.parameters do
    let roots := match passed[p.key]? with
      | some actual => actual.toList.flatMap fun (site,text) =>
        let names := (providers site.1).shadow binder
        (typeRoots [Frame.TypeNames.expandNotation text]).filterMap names.nominal?
      | none =>
        let roots := typeRoots (p.default?.toList.map Frame.TypeNames.expandNotation)
        roots.flatMap fun n => args.getD n (bound n)
    args := args.insert p.key roots
  return (typeRoots types).flatMap fun n =>
    match args[n]? with
    | some ts => ts
    | none => if issued.get.contains n then [] else bound n

private def nestedUse (templates : Source.FamilyMap) (origin : Origin) (args : Captured) :
    Parse (Option Frame.DeclarationFamily.Use) := do
  expect "expand"
  let key ← reference
  let some (site,name) := fixedName origin args key.text | return none
  let defs := templates.getD site.1 {}
  return some (← Frame.DeclarationFamily.applyTemplate defs true none {key with text := name})

/-- Follow only known fragment calls. Remove the helper from this path
    to stop recursion, and share identical calls across sibling paths. -/
private def headerReads (f : Frame.DeclarationFamily) (b : Source.HeaderBindings)
    (roles : Frame.PlaceTypes) (needed : Bool) (templates : Thunk Source.FamilyMap)
    (available : Thunk (Std.HashSet Origin)) (passed : Captured) :
    StateM Reads Unit := do
  let scope := b.inputs?.getD {}
  let groups := !passed.isEmpty || !(scope.imports.definitions.getD f.file {}).isEmpty
  let mut owner := if needed && f.body.any (·.contains ':') then b.providers f.file else {}
  -- Without defaults, a literal annotation must contain the first letter
  -- of a defining name. Avoid lexing unrelated template bodies.
  if !owner.isEmpty && !f.parameters.any (·.default?.isSome) then
    let initials := (owner.bindings.keys.map (·.front)).eraseDups
    unless f.body.any (fun row => initials.any row.contains) do owner := {}
  if f.signature?.isSome then return ()
  if !groups && owner.isEmpty then
    unless f.body.any (fun s => Frame.FamilyDirective.starts s.toSubstring.trimLeft "expand") do
      return ()
  let mut local_ : Captured := {}
  for p in f.parameters do
    let fallback := p.default?.bind (fixedName f.definitionId local_)
    local_ := local_.insert p.key (passed.getD p.key fallback)
  let identity := Std.HashMap.ofList (f.names.toList.map fun n => (n,n))
  let rows := f.body.mapIdx fun i s => if s.contains '{' then (f.row i identity).text else s.drop f.indent
  let source := "\n".intercalate rows.toList
  let issued := Thunk.mk fun _ => if f.statements then #[] else
    (Source.LocalNames.inventory source).nominal.map (·.1)
  let roles := {roles with groups := scope.reader,issuer? := some ⟨fun _ _ => some f.definitionId,scope.signature?⟩}
  let mut stop := 0
  for row in Source.Rows.all source do
    if row.number ≤ stop then continue
    let .ok (ts,last) := Source.Rows.tokens f.file row | continue
    stop := last.number
    if ts[0]?.any (·.text == "expand") then
      let parser := nestedUse templates.get f.definitionId local_
      let .ok (some u,_) := Pass.finish parser {path := f.file,tokens := ts} | continue
      if _found : u.family.definitionId ∈ available.get then
        let supplied := u.family.parameters.foldl (init := ({} : Captured)) fun args p =>
          if p.input.captured || u.omitted.any (·.1 == p.key) then args
          else args.insert p.key (fixedName f.definitionId local_ (u.bindings.getD p.key ""))
        -- An implicit capture supplies text without caller tokens. Equal
        -- columns alone can also come from an explicit multiline operand.
        let omitted := u.omitted.map Prod.fst ++ u.values.toList.filterMap fun v =>
          if v.supplied?.isSome && v.start == v.stop then some v.formal else none
        let use := (u.family.definitionId,supplied.toList,omitted)
        if (← get).visited.contains use then continue
        modify fun r => {r with visited := r.visited.insert use}
        unless omitted.isEmpty do
          let key := (u.family.definitionId,omitted)
          if let some row := (← get).defaults[key]? <|> expansionDefaults u.family b omitted then
            modify fun r => {r with defaults := r.defaults.insertIfNew key row,expansions := r.expansions.push row}
        let annotations := u.family.parameters.toList.filterMap fun p => match p.input with
          | .capture (.value (some ty)) => some (Frame.TypeNames.expandNotation ty.val)
          | _ => none
        unless annotations.isEmpty do
          let args := annotationTypes u.family (b.providers u.family.file) supplied b.providers annotations
          modify fun r => {r with types := args ++ r.types}
        let remaining := Thunk.pure (available.get.erase u.family.definitionId)
        headerReads u.family b roles true templates remaining supplied
      continue
    for i in [:ts.size] do
      let head := ts[i]!
      unless ["fn","proc","signature"].contains head.text do continue
      let tail := ts.extract (i+1) ts.size
      let closure := head.text == "fn" && tail[0]?.any (fun n => ["(",":"].contains n.text)
      let pre := if closure then #[head,head.toSite.token "_"] else #[head]
      let ts := pre ++ tail
      if !owner.isEmpty || !passed.isEmpty then
        if let .ok h := Frame.Logical.parseTokens f.file none ts {} roles then
          let p := h.declaration.procedure.get!
          let annotations := p.frame.formals.filterMap (·.type)
          let args := annotationTypes f owner passed b.providers annotations p.name issued
          modify fun r => {r with types := args ++ r.types}
      unless groups do continue
      let find? := fun n => (fixedName f.definitionId local_ n).bind fun (site,name) => scope.before site name
      let issuer : Frame.IssuedSignatures := ⟨fun _ _ => some f.definitionId, fun _ n => do
        guard ((find? n.text).isSome || local_.contains (n.text.takeWhile (· != '.')))
        return {tokens := Frame.Logical.captured n}⟩
      for t in headerGroups f.file ts issuer do
        if let some d := find? t.text then modify fun r => {r with signatures := r.signatures.push d}
      if head.text == "signature" then local_ := local_.insert tail[0]!.text none
termination_by available.get.size
decreasing_by
  change (available.get.erase u.family.definitionId).size < available.get.size
  rw [Std.HashSet.size_erase,if_pos _found]
  have h := Std.HashSet.isEmpty_eq_false_iff_exists_mem.mpr ⟨_,_found⟩
  simp only [Std.HashSet.isEmpty_eq_size_eq_zero,beq_eq_false_iff_ne] at h
  omega

/-- Both file and package views use the defining header reader. The package
    contract keeps canonical identities. File queries display lexical names. -/
def templateFacts (files : Source.Files) (selected : Source.Symbols)
    (display? : Option Frame.TypeNames := none) : Except String (Json × List String) := do
  if selected.isEmpty then return (Json.mkObj [],[])
  let spell := display?.elim id (·.resolve)
  let wanted := Std.HashSet.ofList selected.values
  let captured := Thunk.mk fun _ =>
    files.names.values.any (!·.nominals.isEmpty) || files.templateBindings.values.any (!·.nominals.isEmpty) ||
    files.families.values.any fun m => m.values.any fun f => f.statements && f.parameters.any (·.default?.isSome)
  let scopes := Thunk.mk fun _ => files.templateScopes files.families
  let available := Thunk.mk fun _ => Std.HashSet.ofList <| files.families.values.flatMap fun m =>
    m.values.map (·.definitionId)
  let mut facts : Std.HashMap String Json := {}
  let mut types := []
  for (file,names) in files.names do
    if names.own.templates.isEmpty then continue
    let templates := Thunk.mk fun _ => (scopes.get file).definitions
    let defs := files.families.getD file {}
    let groups := (files.frameImports.getD file {}).ownInputs
    let mut pending := Std.HashSet.ofList names.nominals.values
    let mut defaults := {}
    for (name,symbol) in names.own.templates do
      unless wanted.contains symbol do continue
      let some f := defs[name]? <|> groups[name]? | continue
      let captures := templateCaptures f names.nominals
      let schema ← templateSchema f (display?.getD {}) (captures := captures)
      types := schema.types ++ captures.values ++ types
      let mut row := schema.data.setObjVal! "arithmetic" (toJson f.arithmetic.text)
      if display?.isNone then row := row.setObjVal! "name" (toJson symbol)
      if f.assembly || display?.isNone then row := row.setObjVal! "assembly" (toJson f.assembly)
      let bindings := (files.readerInputs?.map (·.bindings file)).get!
      let roles ← bindings.enter (.family f.arithmetic f.definitionId f.roles) {}
      let reads : Reads := if bindings.inputs?.isNone && !captured.get then {defaults} else
        ((headerReads f bindings roles (f.file != file || !pending.isEmpty) templates available {}).run {defaults}).2
      defaults := reads.defaults
      for ty in typeRoots reads.types do pending := pending.erase ty
      types := reads.types ++ types
      let mut signatures := #[]
      for d in reads.signatures do
        let contract ← templateSchema d (display?.getD {})
        types := contract.types ++ types
        signatures := signatures.push contract.data
      unless signatures.isEmpty do row := row.setObjVal! "signatures" (.arr signatures)
      unless reads.expansions.isEmpty do row := row.setObjVal! "expansions" (.arr reads.expansions)
      let constants := defaultConstants f bindings
      unless constants.isEmpty do row := row.setObjVal! "constants" (Json.mkObj constants)
      unless f.roles.isEmpty do
        row := row.setObjVal! "roles" (roleFacts roles spell)
        types := roles.defaultType.toList ++ roles.named.values ++ types
      facts := facts.insert symbol row
  let rows := selected.toList.filterMap fun (name,id) => facts[id]?.map (name,·)
  return (Json.mkObj rows,typeRoots types)

end Vive.Surface.Driver
