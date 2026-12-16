-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.FileSignature

/-! Observe the declaring file of each short name used by a draft caller.
    A procedure may arrive through a transitive file import or have a
    different worker symbol under a named module. -/
namespace Migration
open Vive Lean

/-- Keep the schema owner when a draft lookup used the generated name.
    Numeric workers and byte columns can have identical spellings. -/
private def columns (frame : Source.FrameSource) (local_ : Bool) : Array (String × String × Bool) := Id.run do
  let mut result := #[]
  -- A flat table can shadow a dependency column or match a draft dotted read.
  let names := frame.scope.tables.keys ++ (if local_ then frame.privateTables.keys else [])
  for n in names do
    if n.contains '_' then result := result.push (n,n,false)
  for (_,_,_,decls) in frame.interfaces do
    for d in decls do
      if !local_ && d.isPrivate then continue
      let fields ← match d.words with
        | ["table",n] =>
          let row := d.body[0]!
          pure (Surface.Frame.CodeColumns.readColumns n row (row.words.drop 1))
        | "codes" :: _ => pure (Surface.Frame.CodeColumns.columns d id)
        | _ => continue
      for col in fields.toOption.getD #[] do
        result := result.push (col.name,d.words[1]!,col.encoding matches .bytes)
  return result

def fileColumns (files : Source.Files) : List (String × String × Bool) :=
  files.preparedFrames.toList.flatMap fun (_,f) => (columns f false).toList

private def sourceNames (files : Source.Files) (families : Source.FamilyMap)
    (file source : String) : List String := Id.run do
  let frame := files.preparedFrames.getD file {}
  let own := frame.scope
  let mut names := Std.HashSet.ofList (own.calls.typeOrigins.keys ++ own.codes.direct.keys ++
    own.codes.staticTables.keys ++ own.tables.keys ++ (families.getD file {}).keys)
  for (worker,owner,bytes) in columns frame false do
    if !bytes && owner != worker then names := (names.erase worker).insert owner
  for (n,c) in own.calls.own do
    if c.origin.words.head? != some "private" then
      names := names.insert (c.frame.member.elim n (·.protocol))
  for n in (files.frameImports.getD file {}).ownInputs.keys do names := names.insert (n.drop 2)
  if let some m := files.declaredModule? file then
    let (_,public_) := Source.FileNames.ofModule m ""
    names := (names.insertMany public_.procedures.keys).insertMany public_.types.bindings.keys
    -- A braced frame publishes the protocol and the source type names.
    -- Its declared module stores method workers and qualified records.
    for d in m.declarations do
      if d.isPrivate then continue
      let some p := d.procedure | continue
      if let some member := p.frame.member then
        names := (names.erase (Source.Targets.name p.name)).insert member.protocol
    for (name,symbol) in (files.names.getD file {}).types.bindings do
      if public_.types.bindings.contains symbol then names := names.insert name
  let text := frame.expansion.elim source (·.source)
  return (Source.Rows.foldVisible text (fun seen row =>
    if Source.RowHead.begins row.slice ["layouts"] then seen.insert (Source.lineTokens row.slice)[1]!
    else seen) names).toList

structure Members where
  names : Array (String × List String)
  templates : List (String × String)
  layouts : Std.HashMap String String
  frameSlots : List (String × Json)
  grants : Std.HashMap String (Std.HashMap String String)

def layoutName? (d : Source.Declaration) : Option String :=
  match d.words with
  | "bytefields" :: name :: _ | "frame" :: name :: _ => some name
  | _ => none

/-- Read generated layouts before they expand into offsets or slots.
    Draft maps get concrete names at specialization. -/
def fileNames (files : Source.Files) (modules : List Source.Module)
    (procs : List Core.Proc) (label : String → String) : Members := Id.run do
  let available := files.availableFamilies.toOption.getD {}
  let mut extra : Std.HashMap String (List String) := {}
  let mut layouts := {}
  let mut frameSlots := []
  for m in modules do
    for d in m.declarations do
      if let some name := layoutName? d then
        let file := m.file.getD ""
        extra := extra.insert file (name :: extra.getD file [])
        layouts := layouts.insert name file
        if let "frame" :: _ :: spec := d.words then
          if let .ok frame := FrameSyntax.declare file name spec then
            frameSlots := (name,toJson (frame.fields.map (·.name))) :: frameSlots
  let mut grants := {}
  for p in procs do
    for slot in p.args do
      if let some g := slot.brand then
        grants := grants.insert p.origin ((grants.getD p.origin {}).insert g.frame g.owner)
    if p.byteMap.isSome && !p.isPrivate then extra := extra.insert p.origin (p.sourceName :: extra.getD p.origin [])
  let names := files.texts.toArray.map fun (file,src) =>
    (file,extra.getD (label file) [] ++ sourceNames files available file src)
  let templates := available.toList.flatMap fun (file,defs) => defs.keys.map fun name => (name,file)
  return {names,templates,layouts,frameSlots,grants}

/-- A published group stores Core types. Write its loans and dimensions in
    Surface source while retaining qualified nominal names. -/
private def inputType (qualified : String → Bool) (ty : String) : String :=
  render ty.length ty
where
  render : Nat → String → String
    | 0, s => s
    | fuel+1, s => Id.run do
      if s.back != '>' && (!s.startsWith "slice." || qualified s) then return s
      let .ok (name,args) := Core.typeApplication s | return s
      let args := args.map (render fuel)
      match name, args with
      | "ref", [t] => return "&" ++ t
      | "slice", [t] => return t ++ "[]"
      | "array", [t,n] => if n != "prefix" then return t ++ "[" ++ n ++ "]"
      | _, _ => pure ()
      return name ++ "<" ++ ",".intercalate args ++ ">"

/-- The expanded rows include generic members that do not yet have a
    closed instance. Checked targets include methods and implicit calls.
    The flag tells whether the file can reach every observed nominal type
    through its own imports. -/
def bindings (files : Source.Files) (path : String) (checked : Core.Checked) (source label : String)
    (exports : Members) : Json × Bool := Id.run do
  let frame := files.preparedFrames.getD path {}
  let mut numericSites := #[]
  for (_,_,_,decls) in frame.interfaces do
    for d in decls do
      if let ["table",name] := d.words then
        numericSites := numericSites.push (d.body[0]!.number,name)
  let env := (files.frameImports.getD path {}).includeProvider frame.localScope
  let mut used : Std.HashSet String := {}
  for p in checked.procs do
    if p.decl.origin == label then
      for l in p.decl.body do used := used.insertMany (Source.Targets.ofInstruction l.content)
  -- A scoped slice call lowers to a generated worker. Recover its name
  -- only when the local binding resolves to the same declaring file.
  let workers := checked.procs.filterMap fun p => do
    let d := p.decl
    guard (used.contains d.name && d.name != d.sourceName)
    guard ((env.calls.find? d.sourceName).bind (·.modulePath) == some d.origin)
    return d
  used := used.insertMany (workers.map (·.sourceName))
  let text := source ++ frame.expansion.elim "" (fun e => "\n" ++ e.source)
  used := Source.Rows.foldVisible text (fun seen row =>
    if Source.RowHead.begins row.slice ["map"] || Source.RowHead.begins row.slice ["private","map"] then
      seen.insertMany ((Source.lineTokens row.slice).filterMap fun w => (w.splitOn ":")[1]?)
    else seen) used
  let words := Std.HashSet.ofList (text.split fun c => !c.isAlphanum && c != '_')
  let types := env.calls.nominals
  let lexical := (files.names.getD path {}).types.bindings
  let names := {types with provider? := fun n => (env.codes.group? n).map Surface.Frame.CodeGroup.family <|> types.provider? n}
  let opened := fun name => types.opened? name <|> names.opened? name
  let mut selected := #[]
  for name in words do
    if !Identifier.valid name then continue
    if let some target := opened name then
      selected := selected.push #["types",name,target]
      used := used.insert target
    if let .ok (target,_) := env.calls.prefixTarget env.shapes default name then
      if target != name then
        selected := selected.push #["calls",name,target]
        used := used.insert target
    if env.calls.contains name || (env.calls.firstMember? name).isSome || (env.codes.group? name).isSome ||
        (env.codes.namedRows? name).isSome || (env.templates.lookup? name).isSome ||
        env.knowsType name || lexical.contains name || exports.layouts.contains name || (env.inputTemplates.lookup? (".." ++ name)).isSome then
      used := used.insert name
  -- A private type has a lexical declaration even when the resolved
  -- nominal comes from a dependency.
  let mut privateTypes : Std.HashMap String Source.Line := {}
  for alias in frame.localNames.aliases do
    if alias.site.words.head? == some "private" then
      privateTypes := privateTypes.insert alias.name {alias.site with file := some path}
    used := used.insert alias.target
    let kind := if alias.kind == .procedure then "calls" else "types"
    selected := selected.push #[kind,alias.name,alias.target]
  let grants := exports.grants.getD label {}
  let origins := used.toList.filterMap fun name => do
    let origin ← (env.calls.find? name).bind (·.modulePath) <|>
      (env.templates.lookup? name).map (·.file) <|>
      (env.inputTemplates.lookup? (".." ++ name)).map (·.file) <|> grants[name]?
    return (name,origin)
  let declaredWorkers := workers.filterMap fun d =>
    if d.origin != label then some (d.sourceName,(d.location,d.sourceName)) else none
  let callees := declaredWorkers ++ checked.procs.filterMap fun p =>
    if used.contains p.decl.name && p.decl.origin != label then
      some (p.decl.name,(p.decl.location,p.decl.sourceName)) else none
  -- A local reference has a declaration site. A reference before that
  -- declaration can still read the provider's identically named group.
  let rendered := frame.expansion.elim source (·.source)
  let localInputs := if !words.contains "signature" then [] else
    Source.Rows.foldHeaders rendered (Source.Comments.hidden rendered) (fun acc row => Id.run do
      unless Source.Bodies.isSignatureDeclaration row.slice do return acc
      let .ok ts := Surface.lexFrame path row.slice.toString row.number | return acc
      if Surface.Frame.Logical.isDefaults ts then return acc
      let t := ts[if ts[0]!.text == "pub" then 2 else 1]!
      return (t.text,toJson (t.line,t.column)) :: acc) []
  let inputs := used.toList.filterMap fun name => do
    let key := ".." ++ name
    let group ← (env.inputs?.bind fun s => s.imports.lookup? key) <|> env.ownInputs[key]?
    let roles ← group.inputs?
    let fields := roles.val.map fun p =>
      let path := if p.inputPath.isEmpty then [p.name] else p.inputPath
      let opening := p.opening?.map fun b => match b.names with
        | .fields ns => ns
        | .alias n => [n.text]
        | .remaining _ => []
      let ty := inputType (fun n => lexical.contains n || types.bindings.contains n) p.ty
      Json.arr #[toJson path, .str ty, .str p.mode, toJson p.defaultValue?, toJson opening]
    return (name, toJson (group.file, fields))
  let tables := used.toList.filterMap fun name => do
    let some (.table table) := env.codes.namedRows? name | none
    return (name,toJson table.rows)
  let mut annotations := words
  -- A projected fragment can consume a catalog entirely. Resolve its
  -- possible names in the caller's scope for the observed selectors.
  annotations := annotations.insertMany (env.tables.keys ++ frame.privateTables.keys)
  for books in env.codes :: files.preparedFrames.values.map (·.scope.codes) do
    annotations := annotations.insertMany (books.direct.keys ++ books.staticTables.keys)
  -- A joined selector may consume an open name without emitting it.
  -- Publish the available bindings separately from the names read in text.
  for stem in types.prefixes do
    for full in annotations.toList do
      if !full.startsWith stem then continue
      let name := full.drop stem.length
      if !words.contains name && opened name == some full then
        selected := selected.push #["selector",name,full]
        annotations := annotations.insert name
  -- A nested input can carry a type whose spelling appears only in a
  -- privately imported group. Its binding still belongs to that file.
  for group in (files.frameImports.getD path {}).ownInputs.values do
    if let some roles := group.inputs? then
      for p in roles.val do
        annotations := annotations.insertMany (p.ty.split fun c => !c.isAlphanum && c != '_')
  -- Generated collections belong to the file that expanded them. An
  -- authored row can point into an imported template.
  -- As in importFields, local names win, then the last direct import.
  let direct := path :: (files.dependencies.getD path []).reverse
  let paths := Source.importsFor files.dependencies path
  let collection (owns : Source.FrameSource → Bool) :=
    let found := fun file => owns (files.preparedFrames.getD file {})
    direct.find? found <|> (exports.names.find? fun (file,_) => paths.contains file && found file).map Prod.fst
  let codeOwner (family : String) := collection (·.scope.codes.direct.contains family)
  -- The type issuer need not own the identically spelled code family.
  let symbols := (used.insertMany frame.scope.codes.direct.keys).toList
  let typeHeads := symbols.filterMap fun name => do
    let site ← (env.calls.typeOrigins.getD name []).head?
    let (_,_, _ :: head :: _) := Source.recordModifiers site.words | none
    return (name,toJson head)
  -- A type alias can construct an alternative without owning its ordinal catalog.
  let caseTags := symbols.filterMap fun name => do
    let .ok (family,_) := env.shapes.application (types.annotation name) | none
    let .variant tags := (← env.shapes.lookup? family).layout | none
    return (name,toJson tags.keys)
  let variantTags := symbols.filterMap fun name => do
    let group ← env.codes.group? name
    let file ← codeOwner group.family
    let scope := (files.preparedFrames.getD file {}).scope
    let site ← (scope.calls.typeOrigins.getD group.family []).head?
    guard ((Source.recordModifiers site.words).2.2.head? == some "variant")
    return (name,toJson (group.members.map Prod.fst,site.words.head? == some "private"))
  let catalog? := fun (target : String) => Id.run do
    if frame.privateTables.contains target then
      return some (some path,toJson target)
    if env.tables.contains target then
      let owner := collection (·.scope.tables.contains target)
      return some (owner,toJson target)
    if let some group := env.codes.group? target then
      let owner := codeOwner group.family <|>
        (exports.names.find? fun (file,members) => file != path && members.contains group.family).map Prod.fst
      return some (owner,toJson group.family)
    if let some (.table table) := env.codes.namedRows? target then
      let owner := collection (·.scope.codes.staticTables.contains target) <|> table.site.file
      return some (some (owner.getD path),toJson table.site.number)
    return none
  -- A type selection and a catalog read can use the same short name.
  let mut aliasCatalogs := []
  let mut pairedCodes := []
  let mut sharedCodes := []
  let mut typeOwners := []
  let mut localTypes := []
  let mut syntaxNames := []
  for name in annotations.toList.reverse do
    let target := (lexical[name]? <|> types.opened? name).getD (names.resolve name)
    let nominal := privateTypes[name]? <|> (env.calls.typeOrigins.getD target []).head?
    let mut site := catalog? target
    -- A code family and a numeric table could have separate issuers.
    -- A table with named columns registers its workers, not its heading.
    if name == target && (env.codes.group? name).any (·.family == name) then
      let flat := env.tables.contains name || frame.privateTables.contains name
      let table := if flat then site.bind Prod.fst else if numericSites.any (·.2 == name) then some path else
        collection fun p => p.interfaces.values.any fun (_,_,ds) => ds.any fun d => !d.isPrivate && d.words == ["table",name]
      if let (some book,some table) := (codeOwner name,table) then
        if book != table && nominal.bind (·.file) != some book then
          pairedCodes := (name,toJson book) :: pairedCodes
          site := some (some (if book == path then book else table),toJson name)
          if flat && book == path then aliasCatalogs := (name,some table) :: aliasCatalogs
    if name != target then
      if let some (owner,member) := catalog? name then
        if owner == some path then site := some (owner,member)
        else if member != toJson target then
          aliasCatalogs := (name,owner) :: aliasCatalogs
          -- A local variant or scalar leaves the collection role available.
          let local_ := nominal.any fun d => d.file == some path &&
            ((Source.recordModifiers d.words).2.2.head? == some "variant" ||
              (env.calls.storageType? target).any (·.isScalar))
          let pureCodes := (owner.bind (files.preparedFrames[·]?)).any fun provider =>
            !provider.scope.calls.typeOrigins.contains name
          if member == toJson name && local_ && pureCodes then sharedCodes := name :: sharedCodes
    else if let some (book,_) := site then
      -- Two imports may have supplied the type and the codes independently.
      if let some file := nominal.bind (·.file) then
        if file != path && book != some file then
          if book == some path then localTypes := (name,file) :: localTypes
          else
            aliasCatalogs := (name,book) :: aliasCatalogs
            typeOwners := (name,file) :: typeOwners
            site := none
    if let some entry := site then
      syntaxNames := ((name,toJson entry),true) :: syntaxNames
    else if let some origin := nominal <|>
        (env.calls.firstMember? target).map (fun member => {member.origin with file := member.modulePath}) then
      syntaxNames := ((name,toJson origin.location),paths.contains (origin.file.getD path)) :: syntaxNames
  let linked := syntaxNames.filterMap fun ((name,_),local_) => if local_ then none else some name
  -- A family can generate both the interface and its method names.
  let mut protocols := frame.localScope.calls.own.toList.filterMap fun (n,c) =>
    c.frame.member.map fun member => (n,member.protocol)
  if let some m := files.declaredModule? path then
    for d in m.declarations do
      let some p := d.procedure | continue
      if let some member := p.frame.member then
        protocols := (Source.Targets.name p.name,member.protocol) :: protocols
  -- A skipped call has no lookup trace, but its receiver can still have
  -- a checked type. Type-specific workers take precedence over interfaces.
  let mut methods := #[]
  if !env.calls.associated.isEmpty then
    let candidates := (env.calls.memberNames (·.declaring.keys)).filter words.contains
    let mut receivers : Std.HashSet Core.Ty := {}
    for p in checked.procs do
      if p.decl.origin == label then
        receivers := receivers.insertMany ((p.decl.args ++ p.decl.locals).map (·.ty))
    for ty in receivers do
      let name := ty.spelling
      let heads := (Surface.Frame.Callables.receiverHeads name).toOption.getD []
      for method in candidates do
        if heads.any (fun h => (env.calls.find? (h ++ "_" ++ method)).isSome) then continue
        if let .ok (some target) := env.calls.boundMember? name method ty.referent then
          methods := methods.push (name,method,target)
  let report := Json.mkObj [("protocols",toJson protocols), ("boundMethods",toJson methods), ("callees",toJson callees), ("linkedTypes",toJson linked),
    ("pairedCodes",Json.mkObj pairedCodes), ("aliasCatalogs",toJson aliasCatalogs), ("sharedCodes",toJson sharedCodes),
    ("numeric",toJson (words.toList.filter fun n => n != "bool" && (Core.TypeExpr.builtinAtom n).any (·.isScalar))),
    ("privateTypes",toJson privateTypes.keys), ("privateTables",toJson frame.privateTables.keys),
    ("declaresLayout",toJson (exports.layouts.values.contains label)),
    ("syntax",Json.mkObj (syntaxNames.map Prod.fst)), ("origins",toJson (origins ++ typeOwners)), ("workers",Json.mkObj (workers.map fun d => (d.name,toJson d.sourceName))),
    ("numericSites",toJson numericSites),
    ("selected",toJson selected), ("used",toJson used.toList), ("columns",toJson (columns frame true)),
    ("caseTags",Json.mkObj caseTags),
    ("variantTags",Json.mkObj variantTags), ("localTypes",toJson localTypes), ("typeHeads",Json.mkObj typeHeads),
    ("qualifiedSlices",toJson ((lexical.keys ++ types.bindings.keys).filter (·.startsWith "slice."))),
    ("localInputs",Json.mkObj localInputs), ("publishedInputs",Json.mkObj inputs), ("tables",Json.mkObj tables)]
  return (report,linked.isEmpty)

end Migration
