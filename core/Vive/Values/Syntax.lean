import Vive.Values.Aliases
import Vive.Values.ByteMap
import Vive.Values.LayoutFamilies
import Vive.Values.LiteralTable

/-! Source declarations for checked values. Imports and nominal names are resolved
    across the linked files before instruction checking. -/
namespace Vive.Values

open Vive.SourceSlots (identifier)

private abbrev Resolve := List String → String → Result Ty

private def tokens (s : String) : List String := Id.run do
  let mut words := #[]
  let mut depth := 0
  let mut start : String.Pos := 0
  let mut pos : String.Pos := 0
  while !s.atEnd pos do
    let c := s.get pos
    if c == '#' then break
    let next := s.next pos
    if c.isWhitespace && depth == 0 then
      if start != pos then words := words.push (s.extract start pos)
      start := next
    else if c == '<' then depth := depth + 1
    else if c == '>' then depth := depth - 1
    pos := next
  if start != pos then words := words.push (s.extract start pos)
  return words.toList

def problemAt (loc : String) (r : Result α) : Result α :=
  r.mapError (fun msg => if msg.startsWith (loc ++ ":") then msg else s!"{loc}: {msg}")

private def slot (resolve : Resolve) (params : List String) (location token : String) : Result Slot := do
  let [name, spelling] := token.splitOn ":" | throw s!"expected name:type, got '{token}'"
  let (name, vacant) ← SourceSlots.storageSlotName name
  let (spelling, origins, secondView) ← match spelling.splitOn "@" with
    | [ty] => pure (ty, [], none)
    | [ty, roots] => match roots.splitOn "&" with
      | [names] => do pure (ty, ← (names.splitOn "|").mapM identifier, none)
      | [a,b] => do pure (ty, [← identifier a], some (← identifier b))
      | _ => throw "a paired position requires two view names"
    | _ => throw s!"expected one borrow-source annotation in '{token}'"
  return { name, ty := ← resolve params spelling, live := !vacant, loanFrom := origins.head?,
           otherOrigins := origins.tail, secondView, location := some location }

private def distinct (kind : String) (names : List String) : Result Unit := do
  unless names.Nodup do throw s!"duplicate {kind}"

private def listOrDash : List String → Result (List String)
  | ["-"] => .ok []
  | [] => .error "expected a list or '-'"
  | ws => .ok ws

private def clause (marker : String) (words : List String) : Result (List String × List String) := do
  let (before, rest) := words.span (· != marker)
  let _ :: after := rest | throw s!"expected '{marker}'"
  return (before, after)

private def typeName (name : String) : Result String := do
  let name ← identifier name
  if reservedTypeName name then throw s!"reserved type name '{name}'"
  return name

private def exitNames (args : List Slot) (words : List String) : Result (List String) := do
  let names ← match words with
    | "=" :: extra => do
      pure ((args.filter (·.live)).map (·.name) ++ (← extra.mapM identifier))
    | _ => (← listOrDash words).mapM identifier
  distinct "exit slot" names
  for name in names do
    unless args.any (fun a => a.name == name) do throw s!"unknown exit slot '{name}'"
  return names

private def header (resolve : Resolve) (loc origin name : String) (isPrivate : Bool) (sig : List String) : Result Proc := do
  let (name, params, keyParams, orderParams) ← declaredProc name
  let "in" :: sig := sig | throw "expected 'in <slots> ok <slots> err <slots>'"
  let (entry, rest) ← clause "ok" sig
  let (yes, no) ← clause "err" rest
  let args ← (← listOrDash entry).mapM (slot resolve params loc)
  distinct "argument name" (args.map (·.name))
  let yes ← exitNames args yes
  let no ← exitNames args no
  return { name, params, args, locals := [], yes, no, labels := [], body := #[], location := loc,
           origin, isPrivate, keyParams, orderParams }

private structure RecordSource where
  location : String
  origin : String
  name : String
  params : List String
  fields : List String
  isPrivate : Bool
  isResource : Bool
  isHostOwned : Bool

private def recordHeader (origin : String) (ln : Line) : Result RecordSource := do
  let (isPrivate, words) := match ln.words with
    | "private" :: ws => (true, ws)
    | ws => (false, ws)
  let kind :: raw :: fields := words | throw "expected a record or resource declaration"
  let isResource := kind == "resource"
  let isHostOwned := kind == "opaque"
  let (name, params) ← declaredName raw
  discard <| typeName name
  if isHostOwned && (!params.isEmpty || !fields.isEmpty) then
    throw "an opaque host type is concrete and has no source fields"
  return ⟨ln.location, origin, name, params, fields, isPrivate, isResource, isHostOwned⟩

private def recordDecl (resolve : Resolve) (r : RecordSource) : Result Record := do
  let (anchor, anchorField, pairedFields, tokens) ← match r.fields with
    | "anchored" :: root :: "via" :: field :: fields =>
      pure (some (← resolve r.params root), some (← identifier field), none, fields)
    | "anchored" :: root :: fields => pure (some (← resolve r.params root), none, none, fields)
    | "paired" :: first :: second :: fields =>
      pure (none, none, some (← identifier first, ← identifier second), fields)
    | tokens => pure (none, none, none, tokens)
  let mut fields := #[]
  let mut readable := #[]
  let mut markers : List String := []
  for token in tokens do
    if token == "read" || token == "order" then
      if markers.contains token then throw s!"'{token}' must precede a field"
      markers := token :: markers
    else
      let s ← slot resolve r.params r.location token
      if s.loanFrom.isSome then throw "only borrowed results can declare a borrow source"
      unless s.live do throw s!"record field '{s.name}' cannot be vacant"
      fields := fields.push { s.toField with isOrderField := markers.contains "order" }
      if markers.contains "read" then readable := readable.push s.name
      markers := []
  if let mark :: _ := markers then throw s!"'{mark}' must precede a field"
  distinct "record field" (fields.toList.map (·.name))
  return { name := r.name, params := r.params, fields := fields.toList, origin := r.origin,
           isPrivate := r.isPrivate, isResource := r.isResource, isHostOwned := r.isHostOwned,
           readableFields := readable.toList, anchor, anchorField, pairedFields }

private def instruction (resolve : Resolve) (params : List String) (ln : Line) : Result Line := do
  if let "call" :: target :: _ := ln.words then
    let (_, spellings) ← nameArg target
    return { ln with resolvedCall := some (← spellings.mapM (resolve params)) }
  return ln

private def appendLine (resolve : Resolve) (p : Proc) (ln : Line) : Result Proc := do
  match ln.words with
  | "tabulate" :: config =>
    if p.tabulate.isSome then throw s!"duplicate tabulate directive in '{p.name}'"
    unless p.body.isEmpty && p.labels.isEmpty do throw "tabulate must precede instructions and labels"
    let [storage, count] := config | throw "expected 'tabulate u8|u16|u32|u64 count'"
    let width ← WordWidth.parse storage
    let some n := count.toNat? | throw s!"expected a decimal table count, got '{count}'"
    return { p with tabulate := some { count := n, width, sourceName := p.name, location := ln.location } }
  | "locals" :: ws =>
    unless p.body.isEmpty && p.labels.isEmpty do throw "locals must precede instructions and labels"
    let extra ← (← listOrDash ws).mapM fun token => do
      let s ← slot resolve p.params ln.location token
      return { s with live := false }
    distinct "slot name" ((p.slots ++ extra).map (·.name))
    return { p with locals := p.locals ++ extra }
  | first :: rest =>
    if first.endsWith ":" then
      let label ← identifier (first.dropRight 1)
      if p.labels.any (fun l => l.1 == label) then throw s!"duplicate label '{label}' in {p.name}"
      let p := { p with labels := p.labels ++ [(label, p.body.size)] }
      if rest.isEmpty then return p
      return { p with body := p.body.push (← instruction resolve p.params { ln with words := rest }) }
    if ["end", "import", "proc", "table", "map", "record", "resource"].contains first then throw s!"unexpected '{first}' in {p.name}"
    return { p with body := p.body.push (← instruction resolve p.params ln) }
  | [] => return p

private structure RawProc where
  header : Line
  name : String
  sig : List String
  isPrivate : Bool
  body : Array Line := #[]
  byteMap : Option MapSpec := none
  mapArgs : Option (List String) := none
  tableWidth : Option WordWidth := none
  foreignSymbol : Option String := none
  deriving Inhabited

private def rawMaps (sets : List LayoutSet) (ln : Line) (isPrivate : Bool) (args : List String) : Result (List RawProc) := do
  let message := "expected 'map name [reverse] input-layout output-layout procedure' or 'map name inplace layout procedure'"
  let name :: layouts := args | throw message
  let reverseInput := layouts.head? == some "reverse"
  let src :: dst :: mapper :: opts := (if reverseInput then layouts.drop 1 else layouts) | throw message
  let capturesWord ← match opts with
    | [] => pure false | ["with", "word"] => pure true | _ => throw "expected map option 'with word'"
  let mapper ← identifier mapper
  return (← layoutInstances sets name src dst).map fun (name, input, separateOutput) =>
    let spec := { input, separateOutput, mapper, capturesWord, reverseInput : MapSpec }
    { header := ln, name, sig := [], isPrivate, byteMap := some spec }

private def pendingMap (ln : Line) (isPrivate : Bool) (args : List String) : RawProc :=
  { header := ln, name := "", sig := [], isPrivate, mapArgs := some args }

private def rawTable (ln : Line) (isPrivate : Bool) (args : List String) : Result RawProc := do
  let [name, width] := args | throw "expected 'table name u8|u16|u32|u64'"
  return { header := ln, name := ← identifier name, sig := [], isPrivate, tableWidth := some (← WordWidth.parse width) }

private structure Source where
  path : String
  aliases : List Line := []
  layouts : List Line := []
  records : List Line := []
  procs : List RawProc := []
  deriving Inhabited

private def parseFile (path : String) (source : String) : Result Source := do
  let mut doc : Source := { path }
  let mut current : Option RawProc := none
  for (line, number) in (source.splitOn "\n").zipIdx 1 do
    let words := tokens line
    if words.isEmpty then continue
    let loc := s!"{path}:{number}"
    let ln : Line := { location := loc, words }
    if let some p := current then
      if words == ["end"] then
        if p.body.isEmpty && p.tableWidth.isNone then throw s!"{loc}: empty procedure '{p.name}'"
        doc := { doc with procs := doc.procs ++ [p] }
        current := none
      else
        current := some { p with body := p.body.push ln }
    else
      match words with
      | ["import", "storage"] => pure ()
      | ["import", dep] =>
        unless dep.endsWith ".vive" && (System.FilePath.mk dep).isRelative do
          throw s!"{loc}: expected 'storage' or a relative .vive import, got '{dep}'"
      | "record" :: _ | "resource" :: _ | "opaque" :: _ => doc := { doc with records := doc.records ++ [ln] }
      | "private" :: "record" :: _ => doc := { doc with records := doc.records ++ [ln] }
      | "type" :: _ => doc := { doc with aliases := doc.aliases ++ [ln] }
      | "layouts" :: _ => doc := { doc with layouts := doc.layouts ++ [ln] }
      | "map" :: args => doc := { doc with procs := doc.procs ++ [pendingMap ln false args] }
      | "private" :: "map" :: args => doc := { doc with procs := doc.procs ++ [pendingMap ln true args] }
      | "table" :: args => current := some (← problemAt loc (rawTable ln false args))
      | "private" :: "table" :: args => current := some (← problemAt loc (rawTable ln true args))
      | "private" :: "foreign" :: "trusted" :: "nounwind" :: "proc" :: name :: "c" :: symbol :: sig =>
        doc := { doc with procs := doc.procs ++ [{ header := ln, name, sig, isPrivate := true, foreignSymbol := some symbol }] }
      | "proc" :: name :: sig => current := some { header := ln, name, sig, isPrivate := false }
      | "private" :: "proc" :: name :: sig => current := some { header := ln, name, sig, isPrivate := true }
      | _ => throw s!"{loc}: expected an import, type, record, resource, procedure, table or map declaration"
  if let some p := current then
    let kind := if p.tableWidth.isSome then "table" else "procedure"
    throw s!"{p.header.location}: {kind} '{p.name}' has no 'end'"
  return doc

private def readAt (path : System.FilePath) (site : Option String) (action : IO α) : IO α := do
  try action catch e =>
    throw <| IO.userError ((site.map (· ++ ": ") |>.getD "") ++ s!"cannot load {path}: {e}")

/-- Source paths and texts in declaration order. -/
abbrev SourceTexts := List (String × String)

structure SourceInput where
  texts : SourceTexts := []
  usesStorage : Bool := false

private partial def load (path : System.FilePath) (input : SourceInput)
    (site : Option String := none) : IO SourceInput := do
  let path ← readAt path site (IO.FS.realPath path)
  if (input.texts.lookup path.toString).isSome then return input
  let source ← readAt path site (IO.FS.readFile path)
  let mut input := { input with texts := (path.toString, source) :: input.texts }
  for (line, number) in (source.splitOn "\n").zipIdx 1 do
    if (line.toSubstring.trimLeft.dropPrefix? "import".toSubstring).isNone then continue
    if let ["import", dep] := tokens line then
      if dep == "storage" then input := { input with usesStorage := true }
      else if dep.endsWith ".vive" && (System.FilePath.mk dep).isRelative then
        input ← load ((path.parent.getD ".") / dep) input (some s!"{path}:{number}")
  return input

/-- Read canonical source files in relative-import traversal order. -/
def readInput (path : System.FilePath) : IO SourceInput := do
  let input ← load path {}
  return { input with texts := input.texts.reverse }

private def procedure (resolve : Resolve) (file : String) (raw : RawProc) : Result Proc := do
  let loc := raw.header.location
  if let some spec := raw.byteMap then return spec.elaborate raw.name file loc raw.isPrivate
  if let some width := raw.tableWidth then return ← WordTable.procedure raw.name file loc raw.isPrivate width raw.body
  let mut p ← problemAt loc (header resolve loc file raw.name raw.isPrivate raw.sig)
  if let some symbol := raw.foreignSymbol then
    return { p with foreignSymbol := some symbol }
  for ln in raw.body do p ← problemAt ln.location (appendLine resolve p ln)
  if p.body.isEmpty then throw s!"{loc}: empty procedure '{p.name}'"
  if p.labels.any (fun l => l.2 ≥ p.body.size) then throw s!"{loc}: label without an instruction in {p.name}"
  return p

/-- Source-order declarations with indexed module-local and public lookup. -/
structure ProcedureScope where
  procs : List Proc
  locals : Std.HashMap (String × String) Proc := {}
  publics : Std.HashMap String Proc := {}
  names : Std.HashSet String := {}

private def ProcedureScope.index (procs : List Proc) : Result (ProcedureScope × Std.HashSet String) := do
  let mut locals : Std.HashMap (String × String) Proc := {}
  let mut publics : Std.HashMap String Proc := {}
  let mut names : Std.HashSet String := {}
  let mut shared : Std.HashSet String := {}
  for p in procs do
    let key := (p.origin, p.name)
    if locals.contains key || (!p.isPrivate && publics.contains p.name) then
      throw s!"{p.location}: duplicate procedure '{p.name}'"
    locals := locals.insert key p
    if !p.isPrivate then publics := publics.insert p.name p
    if names.contains p.name then shared := shared.insert p.name
    else names := names.insert p.name
  return (⟨procs, locals, publics, names⟩, shared)

def ProcedureScope.bind (procs : List Proc) : Result ProcedureScope := do
  let (scope, shared) ← ProcedureScope.index procs
  if shared.isEmpty then return scope
  let mut locals := scope.locals
  let mut linked := #[]
  let mut ids : Std.HashSet String := {}
  for (p, i) in procs.zipIdx do
    let d := if p.isPrivate && shared.contains p.name then
        { p with name := s!"{p.name}@{i}" } else p
    if d.name != p.name then locals := locals.insert (p.origin, p.name) d
    -- '@' is unspellable in source; a programmatic declaration could still collide with a generated ID.
    if ids.contains d.name then throw "duplicate procedure name"
    ids := ids.insert d.name
    linked := linked.push d
  return { scope with procs := linked.toList, locals }

def ProcedureScope.resolve (scope : ProcedureScope) (origin name : String)
    (kind := "procedure") : Result Proc := do
  if let some d := scope.locals[(origin, name)]? then return d
  if let some d := scope.publics[name]? then return d
  if scope.names.contains name then throw s!"procedure '{name}' is private to its module"
  throw s!"unknown {kind} '{name}'"

/-- Resolve linked source texts, including forward declarations. The source
    identity also determines authority to open a private record. -/
def parseProgram (sources : SourceTexts) : Result Program := do
    let files ← sources.mapM fun (path, source) => parseFile path source
    let aliases ← (files.flatMap (·.aliases)).mapM fun ln =>
      problemAt ln.location (parseAlias ln.location ln.words)
    let rawRecords ← files.flatMapM fun f => f.records.mapM fun ln =>
      problemAt ln.location (recordHeader f.path ln)
    let arities := rawRecords.map fun r => (r.name, r.params.length)
    validateAliases aliases arities
    let resolve := resolveType aliases arities
    let mut declared := []
    let mut records := []
    for r in rawRecords do
      if declared.contains r.name then throw s!"{r.location}: duplicate record '{r.name}'"
      declared := r.name :: declared
      records := records ++ [← problemAt r.location (recordDecl resolve r)]
    let sets ← (files.flatMap (·.layouts)).mapM fun ln =>
      problemAt ln.location (LayoutSet.parse ln.words)
    distinct "layout set" (sets.map (·.name))
    let procs ← files.flatMapM fun f => do
      let raw ← f.procs.flatMapM fun d => do
        if let some args := d.mapArgs then
          problemAt d.header.location (rawMaps sets d.header d.isPrivate args)
        else pure [d]
      raw.mapM (procedure resolve f.path)
    discard <| ProcedureScope.index procs
    return { records, procs }

/-- Link each canonical file once, then resolve its declarations. -/
def readProgram (path : System.FilePath) : IO Program := do
  IO.ofExcept <| parseProgram (← readInput path).texts

end Vive.Values
