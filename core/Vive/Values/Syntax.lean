import Vive.Values.Aliases
import Vive.Values.ByteFields
import Vive.Values.ByteMap
import Vive.Values.LayoutFamilies
import Vive.Values.LiteralTable
import Vive.Values.SourceScope
import Vive.Values.Syntax.CallResults
import Vive.Values.Syntax.RawProc

/-! Source declarations for checked values. Imports and nominal names are resolved
    across the linked files before instruction checking. -/
namespace Vive.Values

open Vive.SourceSlots (identifier)
open Syntax (RawProc)

private abbrev Resolve := List String → String → Result Ty

private def tokens (s : String) : List String := scan 0 0 0 false false []
where
  keep (start pos : String.Pos) (words : List String) : List String :=
    if start == pos then words else s.extract start pos :: words

  scan (start pos : String.Pos) (depth : Nat) (quoted escaped : Bool) (words : List String) : List String :=
    if h : s.atEnd pos then (keep start pos words).reverse
    else
      have := Nat.sub_lt_sub_left (Nat.gt_of_not_le (mt decide_eq_true h)) (s.lt_next pos)
      let c := s.get pos
      let next := s.next pos
      if quoted then
        scan start next depth (escaped || c != '"') (!escaped && c == '\\') words
      else if c == '"' then scan start next depth true false words
      else if c == '#' then (keep start pos words).reverse
      else if c.isWhitespace && depth == 0 then
        scan next next depth false false (keep start pos words)
      else
        let depth := if c == '<' then depth + 1 else if c == '>' then depth - 1 else depth
        scan start next depth false false words
  termination_by s.endPos.byteIdx - pos.byteIdx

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
  let declaration ← declaredProc name
  let params := declaration.params
  let "in" :: sig := sig | throw "expected 'in <slots> ok <slots> err <slots>'"
  let (entry, rest) ← clause "ok" sig
  let (yes, no) ← clause "err" rest
  let mut formals := #[]
  let mut valueInputs := #[]
  let mut value := false
  for token in ← listOrDash entry do
    if token == "val" then
      if value then throw "expected a word parameter after 'val'"
      value := true
    else
      let arg ← slot resolve params loc token
      formals := formals.push arg
      if value then valueInputs := valueInputs.push arg.name
      value := false
  if value then throw "expected a word parameter after 'val'"
  let args := formals.toList
  distinct "argument name" (args.map (·.name))
  let yes ← exitNames args yes
  let no ← exitNames args no
  return { name := declaration.name, params, args, locals := [], yes, no, labels := [], body := #[], location := loc,
           origin, isPrivate, keyParams := declaration.keyParams, orderParams := declaration.orderParams,
           floatFamily := declaration.floatFamily, valueInputs := valueInputs.toList }

private structure RecordSource where
  location : String
  origin : String
  name : String
  params : List String
  fields : List String
  isPrivate : Bool
  isResource : Bool
  isHostOwned : Bool
  mobile : Bool

private def recordHeader (origin : String) (ln : Line) : Result RecordSource := do
  let (isPrivate, words) := match ln.words with
    | "private" :: ws => (true, ws)
    | ws => (false, ws)
  let mobile := words.head? == some "mobile"
  let kind :: raw :: fields := (if mobile then words.drop 1 else words) | throw "expected a record or resource declaration"
  let isResource := kind == "resource"
  let isHostOwned := kind == "opaque"
  let (name, params) ← declaredName raw
  discard <| typeName name
  if isHostOwned && (!params.isEmpty || !fields.isEmpty) then
    throw "an opaque host type is concrete and has no source fields"
  return ⟨ln.location, origin, name, params, fields, isPrivate, isResource, isHostOwned, mobile⟩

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
           readableFields := readable.toList, anchor, anchorField, pairedFields, mobile := r.mobile }

private def resolveCall (resolve : Resolve) (params : List String) (ln : Line) (target : String) : Result Line := do
  let (_, spellings) ← nameArg target
  return { ln with resolvedCall := some (← spellings.mapM (resolve params)) }

private def appendInstruction (resolve : Resolve) (records : List Record) (p : Proc) (ln : Line) : Result Proc := do
  match ln.words with
  | "call" :: target :: args =>
    let line ← resolveCall resolve p.params ln target
    Syntax.appendCall records p line target args
  | ["set", dst, src] =>
    if records.isEmpty then return { p with body := p.body.push ln }
    if let some (root, fields) := FieldProjection.path? src then
      FieldProjection.read records p ln root fields dst
    else pure { p with body := p.body.push ln }
  | "split.call" :: target :: _ | "ranges.call" :: target :: _ | "edit.call" :: target :: _ =>
    return { p with body := p.body.push (← resolveCall resolve p.params ln target) }
  | _ => return { p with body := p.body.push ln }

/-- Each worker keeps a distinct physical capture. An immutable incoming view
    can supply several descriptors of the same bytes without transferring storage. -/
private def parallelInputs (p : Proc) (seen : List String) (actuals : List String) (ln : Line) :
    Proc × List String := Id.run do
  let mut proc := p
  let mut used := seen
  let mut args := #[]
  for a in actuals do
    let source := if used.contains a then p.args.findIdx? (fun s => s.name == a && s.ty == .bytes) else none
    if let some i := source then
      let name := s!"shared input {i} of parallel {p.body.size} at {proc.locals.length}"
      let capture : Slot := {name, ty := .bytes, live := true, byteSource := some (.input i), location := some ln.location}
      proc := {proc with locals := proc.locals ++ [capture]}
      args := args.push name
    else args := args.push a
    used := a :: used
  return (proc,args.toList)

/-- The ordinary call checker sees all four pairs of worker exits and untouched dispatch refusal.
    Internal labels contain a space and cannot be targeted by source. -/
private def appendParallel (resolve : Resolve) (p : Proc) (ln : Line) (words : List String) : Result Proc := do
  let (left, tail) ← clause "|" words
  let (right, exits) ← clause "->" tail
  let [both, leftOnly, rightOnly, neither, unstarted] := exits
    | throw "parallel requires both, left-only, right-only, neither and unstarted labels"
  let l :: largs := left | throw "parallel requires two named workers"
  let r :: rargs := right | throw "parallel requires two named workers"
  let (p,xs) := parallelInputs p [] largs ln
  let (p,ys) := parallelInputs p largs rargs ln
  let left := l :: xs
  let right := r :: ys
  let start := p.body.size
  let hidden := fun (suffix : String) => s!"parallel {start} {suffix}"
  let labels := [(hidden "left", start+1), (hidden "left yes", start+2), (hidden "left no", start+3)]
  let calls := [["parallel dispatch", "->", hidden "left", unstarted],
    ["call"] ++ left ++ ["->", hidden "left yes", hidden "left no"],
    ["call"] ++ right ++ ["->", both, leftOnly], ["call"] ++ right ++ ["->", rightOnly, neither]]
  let lines ← calls.mapM fun ws => do
    let line := { ln with words := ws }
    if let "call" :: target :: _ := ws then resolveCall resolve p.params line target
    else pure line
  return {p with body := p.body ++ lines.toArray, labels := p.labels ++ labels}

private def appendLine (resolve : Resolve) (records : List Record) (p : Proc) (ln : Line) : Result Proc := do
  match ln.words with
  | "parallel" :: rest => appendParallel resolve p ln rest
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
      if let "parallel" :: ws := rest then return ← appendParallel resolve p ln ws
      return ← appendInstruction resolve records p { ln with words := rest }
    if ["end", "import", "proc", "table", "map", "record", "resource"].contains first then throw s!"unexpected '{first}' in {p.name}"
    return ← appendInstruction resolve records p ln
  | [] => return p

private structure Source where
  path : String
  aliases : List Line := []
  layouts : List Line := []
  byteFields : List Line := []
  records : List Line := []
  procs : List RawProc := []
  bindings : List Line := []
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
      | "mobile" :: "resource" :: _ | "mobile" :: "record" :: _
      | "private" :: "mobile" :: "record" :: _ | "private" :: "record" :: _ => doc := { doc with records := doc.records ++ [ln] }
      | "type" :: _ => doc := { doc with aliases := doc.aliases ++ [ln] }
      | "layouts" :: _ => doc := { doc with layouts := doc.layouts ++ [ln] }
      | "bytefields" :: _ => doc := { doc with byteFields := doc.byteFields ++ [ln] }
      | "map" :: args => doc := { doc with procs := doc.procs ++ [RawProc.pendingMap ln false args] }
      | "private" :: "map" :: args => doc := { doc with procs := doc.procs ++ [RawProc.pendingMap ln true args] }
      | "table" :: args => current := some (← problemAt loc (RawProc.table ln false args))
      | "private" :: "table" :: args => current := some (← problemAt loc (RawProc.table ln true args))
      | "private" :: "foreign" :: args =>
        let decl ← problemAt loc (RawProc.foreign ln args)
        doc := { doc with procs := doc.procs ++ [decl] }
      | "method" :: name :: sig =>
        doc := { doc with procs := doc.procs ++ [{ header := ln, name, sig, isPrivate := false, isMethod := true }] }
      | "private" :: "method" :: name :: sig =>
        doc := { doc with procs := doc.procs ++ [{ header := ln, name, sig, isPrivate := true, isMethod := true }] }
      | "bind" :: _ => doc := { doc with bindings := doc.bindings ++ [ln] }
      | "proc" :: name :: sig => current := some { header := ln, name, sig, isPrivate := false }
      | "private" :: "proc" :: name :: sig => current := some { header := ln, name, sig, isPrivate := true }
      | _ => throw s!"{loc}: {Syntax.expectedDeclaration}"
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
  let mut start : String.Pos := 0
  let mut number := 1
  while !source.atEnd start do
    let stop := source.nextUntil (· == '\n') start
    let line : Substring := ⟨source, start, stop⟩
    if (line.trimLeft.dropPrefix? "import".toSubstring).isSome then
      if let ["import", dep] := tokens line.toString then
        if dep == "storage" then input := { input with usesStorage := true }
        else if dep.endsWith ".vive" && (System.FilePath.mk dep).isRelative then
          input ← load ((path.parent.getD ".") / dep) input (some s!"{path}:{number}")
    if source.atEnd stop then break
    start := source.next stop
    number := number + 1
  return input

/-- Read canonical source files in relative-import traversal order. -/
def readInput (path : System.FilePath) : IO SourceInput := do
  let input ← load path {}
  return { input with texts := input.texts.reverse }

private abbrev MapProcedure := MapSpec → String → String → String → Bool → Proc

private def procedure (mapProcedure : MapProcedure) (resolve : Resolve) (records : List Record) (fields : List ByteFields)
    (file : String) (raw : RawProc) : Result Proc := do
  let loc := raw.header.location
  if let some spec := raw.byteMap then return mapProcedure spec raw.name file loc raw.isPrivate
  if let some width := raw.tableWidth then return ← WordTable.procedure raw.name file loc raw.isPrivate width raw.body
  let mut p ← problemAt loc (header resolve loc file raw.name raw.isPrivate raw.sig)
  if raw.isMethod then return { p with isMethod := true }
  if let some symbol := raw.foreignSymbol then
    return { p with foreignSymbol := some symbol, foreignMode := raw.foreignMode }
  if fields.isEmpty then
    for ln in raw.body do p ← problemAt ln.location (appendLine resolve records p ln)
  else
    for ln in raw.body do
      p ← problemAt ln.location do
        appendLine resolve records p (← ByteFields.resolveLine fields (FieldProjection.recordReceiver p) ln)
  if p.body.isEmpty then throw s!"{loc}: empty procedure '{p.name}'"
  if p.labels.any (fun l => l.2 ≥ p.body.size) then throw s!"{loc}: label without an instruction in {p.name}"
  return p

/-- Byte layouts describe source spelling. Checked operations and host signatures remain in the program. -/
structure SourceDeclarations where
  program : Program
  byteLayouts : List ByteFields

private def parseLinked (mapProcedure : MapProcedure) (sources : SourceTexts) : Result SourceDeclarations := do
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
    let mut reverseFields : List ByteFields := []
    for ln in files.flatMap (·.byteFields) do
      let layout ← problemAt ln.location (ByteFields.parse ln.words)
      if reverseFields.any (·.name == layout.name) then
        throw s!"{ln.location}: duplicate byte layout '{layout.name}'"
      reverseFields := layout :: reverseFields
    let fields := reverseFields.reverse
    let procs ← files.flatMapM fun f => do
      let raw ← f.procs.flatMapM fun d => do
        if let some args := d.mapArgs then
          problemAt d.header.location (RawProc.expandMap sets d.header d.isPrivate args)
        else pure [d]
      raw.mapM (procedure mapProcedure resolve records fields f.path)
    ProcedureScope.checkNames procs
    let bindings ← files.flatMapM fun f => f.bindings.mapM fun line => problemAt line.location do
      let ["bind", spec, target] := line.words | throw "expected 'bind method<T,...> implementation'"
      let (method, args) ← nameArg spec
      return { method, types := ← args.mapM (resolve []), target := ← identifier target,
               origin := f.path, location := line.location : MethodBinding }
    return ⟨{ records, procs, bindings }, fields⟩

/-- Decode the checked-source declaration facts and the program in one pass. -/
def parseSourceDeclarations (sources : SourceTexts) : Result SourceDeclarations :=
  parseLinked MapSpec.elaborate sources

/-- Resolve linked source texts, including forward declarations. The source
    identity also determines authority to open a private record. -/
def parseProgram (sources : SourceTexts) : Result Program :=
  (·.program) <$> parseSourceDeclarations sources

/-- Resolve source declarations for checking, which constructs each map's body. -/
def parseForCheck (sources : SourceTexts) : Result Program :=
  (·.program) <$> parseLinked MapSpec.declaration sources

/-- Link each canonical file once, then resolve its declarations. -/
def readProgram (path : System.FilePath) : IO Program := do
  IO.ofExcept <| parseProgram (← readInput path).texts

end Vive.Values
