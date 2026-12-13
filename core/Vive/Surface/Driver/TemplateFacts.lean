-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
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
  let .ok (header,_) := Frame.Logical.substitute path h.tokens {} {issuer? := some issuer} "" | return #[]
  let mut names := #[]
  for i in [:header.size] do
    if header[i]!.text == "<captured>" then names := names.push header[i+1]!
  return names

private abbrev Origin := String × Nat

private structure Fixed where
  site : Origin
  text : String
  refs? : Option (List (String × String)) := none
  deriving BEq, Hashable

private abbrev Captured := Std.HashMap String (Option Fixed)
private abbrev UseId := Origin × List (String × Option Fixed) × List String
private abbrev Operand := Frame.DeclarationFamily.Operand

private structure Reads where
  visited : Std.HashSet UseId := {}
  reports : Std.HashMap UseId Json := {}
  signatures : Array Frame.DeclarationFamily := #[]
  types : List String := []
  expansions : Array Json := #[]

private def Fixed.refs (a : Fixed) :=
  a.refs?.getD ((typeRoots [Frame.TypeNames.expandNotation a.text]).map fun n => (a.site.1,n))

/-- In `Cell<Item>`, the constructor and its argument can come from
    different files. Keep each type's scope when forwarding the expression. -/
private def fixedName (site : Origin) (args : Captured) (text : String) : Option Fixed :=
  let lookup := fun (name : String) =>
    let root := name.takeWhile (· != '.')
    (args.getD root (some {site,text := root})).map fun a =>
      if name == root then a else {site := a.site, text := a.text ++ name.drop root.length}
  if !text.contains '[' && !text.contains '<' then lookup text else
  let known := args.toList.filterMap fun (key,value) => value.map fun a => (key,a.text)
  let refs := (typeRoots [Frame.TypeNames.expandNotation text]).flatMap fun n =>
    (lookup n).toList.flatMap Fixed.refs
  some {site,text := Frame.Substitution.text text (.ofList known),refs? := some refs}

private def omitted (arg : Operand) := arg.begin_.pos == arg.last.pos

/-- An explicit operand hides the helper's parameter name. A range
    supplying a required operand uses the name as a caller lookup. -/
private def expansion (f : Frame.DeclarationFamily) (b : Source.HeaderBindings)
    (args : List Operand) (supplied : Captured) : Json :=
  let bindings := Thunk.mk fun _ => args.foldl (init := ({} : Frame.Substitution.Bindings)) fun env p =>
    if p.input.captured then env else
    if omitted p then env.insert p.key (Frame.Substitution.text p.text env) else
    ((supplied[p.key]?.join).map fun a => env.insert p.key a.text).getD env
  let spell := fun ty => if bindings.get.isEmpty then ty else Frame.Substitution.text ty bindings.get
  let inputs := args.map fun p =>
    let forwarded := if p.supplied?.isSome && !omitted p then some p.key else none
    Json.mkObj <| templateInput p.input spell ++ Json.opt "name" forwarded
  let scope := b.inputs?.getD {}
  let defaults := args.zipIdx.filterMap fun (p,i) => do
    guard (omitted p)
    -- A signature's shape already follows the generated header.
    guard (p.input.captured || (scope.before f.definitionId p.text).isNone)
    return (i,p.text)
  let row := Json.mkObj [("inputs",toJson inputs)]
  if defaults.isEmpty then row else
  let row := row.setObjVal! "defaults" (toJson defaults)
  let codes := defaultConstants f b ((args.filter omitted).map (·.key)).contains
  if codes.isEmpty then row else row.setObjVal! "constants" (Json.mkObj codes)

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
      | some actual => actual.toList.flatMap fun a =>
        a.refs.filterMap fun (file,n) => ((providers file).shadow binder).nominal? n
      | none =>
        let roots := typeRoots (p.default?.toList.map Frame.TypeNames.expandNotation)
        roots.flatMap fun n => args.getD n (bound n)
    args := args.insert p.key roots
  return (typeRoots types).flatMap fun n =>
    match args[n]? with
    | some ts => ts
    | none => if issued.get.contains n then [] else bound n

private def nestedUse (templates : Source.FamilyMap) (origin : Origin) (args : Captured) :
    Parse (Option (Frame.DeclarationFamily × List Operand)) := do
  expect "expand"
  let key ← reference
  let some name := fixedName origin args key.text | return none
  let some f := (templates.getD name.site.1 {})[name.text]? | return none
  unless f.statements do return none
  return some (f,← Frame.DeclarationFamily.operands f.parameters)

/-- Follow only known fragment calls. Remove the helper from this path
    to stop recursion, and share identical calls across sibling paths. -/
private def headerReads (f : Frame.DeclarationFamily) (b : Source.HeaderBindings)
    (roles : Frame.PlaceTypes) (needed : Bool) (templates : Thunk Source.FamilyMap)
    (available : Thunk (Std.HashSet Origin)) (passed : Captured) :
    StateM Reads Unit := do
  if f.signature?.isSome then return ()
  let scope := b.inputs?.getD {}
  let groups := b.inputs?.isSome && (!passed.isEmpty || !(scope.imports.definitions.getD f.file {}).isEmpty)
  let mut owner := if needed && f.body.any (·.contains ':') then b.providers f.file else {}
  -- Without defaults, a literal annotation must contain the first letter
  -- of a defining name. Avoid lexing unrelated template bodies.
  if !owner.isEmpty && !f.parameters.any (·.default?.isSome) then
    let initials := (owner.bindings.keys.map (·.front)).eraseDups
    unless f.body.any (fun row => initials.any row.contains) do owner := {}
  let typed := !owner.isEmpty || passed.values.any fun v => v.any fun a =>
    !(b.providers a.site.1).isEmpty || a.refs?.any (·.any fun (file,_) => !(b.providers file).isEmpty)
  let expands := fun (row : Substring) => Frame.FamilyDirective.starts row.trimLeft "expand"
  unless groups || typed || f.body.any (fun s => expands s.toSubstring) do return ()
  let mut local_ : Captured := {}
  for p in f.parameters do
    let fallback := p.default?.bind (fixedName f.definitionId local_)
    local_ := local_.insert p.key (passed.getD p.key fallback)
  let identity := Thunk.mk fun _ => Std.HashMap.ofList (f.names.toList.map fun n => (n,n))
  let line := fun i (s : String) => if s.contains '{' then (f.row i identity.get).text else s.drop f.indent
  let issued := Thunk.mk fun _ => if f.statements then #[] else
    (Source.LocalNames.inventory ("\n".intercalate (f.body.mapIdx line).toList)).nominal.map (·.1)
  let roles := {roles with groups := scope.reader,issuer? := some ⟨fun _ _ => some f.definitionId,scope.signature?⟩}
  let mut stop := 0
  for j in [:f.body.size] do
    if j < stop then continue
    unless groups || typed || expands f.body[j]!.toSubstring do continue
    let (last,text) := Frame.FamilyBody.group f.body j
    let text := if !text.contains '{' then text else
      "\n".intercalate ((f.body.extract j last).mapIdx fun i => line (j+i)).toList
    let .ok ts := lex f.file text (j+1) | continue
    stop := last
    if ts[0]?.any (·.text == "expand") then
      let parser := nestedUse templates.get f.definitionId local_
      let .ok (some (g,operands),_) := Pass.finish parser {path := f.file,tokens := ts} | continue
      if _found : g.definitionId ∈ available.get then
        let supplied := operands.foldl (init := ({} : Captured)) fun args p =>
          if p.input.captured || omitted p then args
          else args.insert p.key (fixedName f.definitionId local_ p.text)
        let implicit := operands.filterMap fun p => p.supplied?.map fun _ => p.key
        let use := (g.definitionId,supplied.toList,implicit)
        if (← get).visited.contains use then continue
        let row := ((← get).reports[use]?).getD (expansion g b operands supplied)
        modify fun r => {r with
          visited := r.visited.insert use
          reports := r.reports.insertIfNew use row
          expansions := r.expansions.push row}
        let annotations := operands.filterMap fun p => match p.input with
          | .capture (.value (some ty)) => some (Frame.TypeNames.expandNotation ty.val)
          | _ => none
        unless annotations.isEmpty do
          let args := annotationTypes g (b.providers g.file) supplied b.providers annotations
          modify fun r => {r with types := args ++ r.types}
        let remaining := Thunk.pure (available.get.erase g.definitionId)
        headerReads g b roles true templates remaining supplied
      continue
    for i in [:ts.size] do
      let head := ts[i]!
      unless ["fn","proc","signature"].contains head.text do continue
      let tail := ts.extract (i+1) ts.size
      let closure := head.text == "fn" && tail[0]?.any (fun n => ["(",":"].contains n.text)
      let pre := if closure then #[head,head.toSite.token "_"] else #[head]
      let ts := pre ++ tail
      if typed then
        if let .ok h := Frame.Logical.parseTokens f.file none ts {} roles then
          let p := h.declaration.procedure.get!
          let annotations := p.frame.formals.filterMap (·.type)
          let args := annotationTypes f owner passed b.providers annotations p.name issued
          modify fun r => {r with types := args ++ r.types}
      unless groups do continue
      let find? := fun n => (fixedName f.definitionId local_ n).bind fun a => scope.before a.site a.text
      let issuer : Frame.IssuedSignatures := ⟨fun _ _ => some f.definitionId, fun _ n => do
        guard ((find? n.text).isSome || local_.contains (n.text.takeWhile (· != '.')))
        return {tokens := Frame.Logical.captured n}⟩
      for t in headerGroups f.file ts issuer do
        if let some d := find? t.text then modify fun r => {r with signatures := r.signatures.push d}
      if head.text == "signature" then local_ := local_.insert tail[0]!.text none
termination_by available.get.size
decreasing_by
  change (available.get.erase g.definitionId).size < available.get.size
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
    let mut reports := {}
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
      let reads := ((headerReads f bindings roles (f.file != file || !pending.isEmpty) templates available {}).run {reports}).2
      reports := reads.reports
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
