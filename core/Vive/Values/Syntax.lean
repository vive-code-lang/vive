import Vive.Values.Aliases

/-! Source declarations for checked values. Imports and nominal names are resolved
    across the linked files before instruction checking. -/
namespace Vive.Values

open Vive.SourceSlots (identifier)

/-- A type is an atom wrapped in zero or more `buffer<…>` constructors. -/
def parseTy (param : Option String) (source : String) : Result Ty := do
  let leaf :: wrappers := (source.splitOn "<").reverse | throw "expected a type"
  let closing := String.mk (List.replicate wrappers.length '>')
  unless wrappers.all (· == "buffer") && leaf.endsWith closing do
    throw s!"malformed type '{source}'; expected a name or buffer<type>"
  let atom ← identifier (leaf.dropRight wrappers.length)
  let base ← match atom with
    | "word" => pure Ty.word
    | "owner" => pure Ty.owner
    | "buffer" => throw "expected buffer<type>"
    | n => pure (if param == some n then .var n else .named n)
  return wrappers.foldl (fun ty _ => .buf ty) base

private def splitName (source : String) : Result (String × Option String) := do
  match source.splitOn "<" with
  | [name] => return (← identifier name, none)
  | name :: args =>
    let tail := String.intercalate "<" args
    unless tail.endsWith ">" do throw s!"unterminated type argument in '{source}'"
    let arg := tail.dropRight 1
    return (← identifier name, some arg)
  | [] => throw "expected a procedure name"

/-- Separate a procedure name from its single optional type argument. -/
def nameArg (source : String) : Result (String × Option String) := do
  let (name, arg) ← splitName source
  if let some ty := arg then discard <| parseTy none ty
  return (name, arg)

private abbrev Resolve := Option String → String → Result Ty

private def tokens (s : String) : List String :=
  (((s.splitOn "#").headD "").split Char.isWhitespace).filter (· != "")

/-- Opt in only for an actual import line; comments and substrings do not count. -/
def usesStorage (source : String) : Bool :=
  (source.splitOn "\n").any (fun line => tokens line == ["import", "storage"])

private def problemAt (loc : String) (r : Result α) : Result α :=
  r.mapError (fun msg => if msg.startsWith (loc ++ ":") then msg else s!"{loc}: {msg}")

private def slot (resolve : Resolve) (param : Option String) (token : String) : Result Slot := do
  let [name, spelling] := token.splitOn ":" | throw s!"expected name:type, got '{token}'"
  let vacant := name.endsWith "?"
  let name ← identifier (if vacant then name.dropRight 1 else name)
  return { name, ty := ← resolve param spelling, live := !vacant }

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
  if ["word", "owner", "buffer"].contains name then throw s!"reserved type name '{name}'"
  return name

private def exitNames (args : List Slot) (words : List String) : Result (List String) := do
  if words == ["="] then return (args.filter (·.live)).map (·.name)
  let names ← (← listOrDash words).mapM identifier
  distinct "exit slot" names
  for name in names do
    unless args.any (fun a => a.name == name) do throw s!"unknown exit slot '{name}'"
  return names

private def header (resolve : Resolve) (loc origin name : String) (isPrivate : Bool) (sig : List String) : Result Proc := do
  let (name, param) ← nameArg name
  let param ← param.mapM typeName
  let "in" :: sig := sig | throw "expected 'in <slots> ok <slots> err <slots>'"
  let (entry, rest) ← clause "ok" sig
  let (yes, no) ← clause "err" rest
  let args ← (← listOrDash entry).mapM (slot resolve param)
  distinct "argument name" (args.map (·.name))
  let yes ← exitNames args yes
  let no ← exitNames args no
  return { name, param, args, locals := [], yes, no, labels := [], body := #[], location := loc,
           origin, isPrivate }

private def recordDecl (resolve : Resolve) (name : String) (fields : List String) : Result Record := do
  let fields ← fields.mapM fun token => do
    let s ← slot resolve none token
    unless s.live do throw s!"record field '{s.name}' cannot be vacant"
    pure s.toField
  distinct "record field" (fields.map (·.name))
  return ⟨name, fields⟩

private def instruction (resolve : Resolve) (param : Option String) (ln : Line) : Result Line := do
  if let "call" :: target :: args := ln.words then
    let (name, arg) ← splitName target
    if let some ty := arg then
      let ty ← resolve param ty
      return { ln with words := "call" :: (name ++ "<" ++ ty.spelling ++ ">") :: args }
  return ln

private def appendLine (resolve : Resolve) (p : Proc) (ln : Line) : Result Proc := do
  match ln.words with
  | "locals" :: ws =>
    unless p.body.isEmpty && p.labels.isEmpty do throw "locals must precede instructions and labels"
    let extra ← (← listOrDash ws).mapM fun token => do
      let s ← slot resolve p.param token
      return { s with live := false }
    distinct "slot name" ((p.slots ++ extra).map (·.name))
    return { p with locals := p.locals ++ extra }
  | first :: rest =>
    if first.endsWith ":" then
      let label ← identifier (first.dropRight 1)
      if p.labels.any (fun l => l.1 == label) then throw s!"duplicate label '{label}' in {p.name}"
      let p := { p with labels := p.labels ++ [(label, p.body.size)] }
      if rest.isEmpty then return p
      return { p with body := p.body.push (← instruction resolve p.param { ln with words := rest }) }
    if ["end", "import", "proc", "record"].contains first then throw s!"unexpected '{first}' in {p.name}"
    return { p with body := p.body.push (← instruction resolve p.param ln) }
  | [] => return p

private structure RawProc where
  header : Line
  name : String
  sig : List String
  isPrivate : Bool
  body : Array Line := #[]
  deriving Inhabited

private structure Source where
  path : String
  aliases : List Line := []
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
    let ln : Line := ⟨loc, words⟩
    if let some p := current then
      if words == ["end"] then
        if p.body.isEmpty then throw s!"{loc}: empty procedure '{p.name}'"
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
      | "record" :: _ => doc := { doc with records := doc.records ++ [ln] }
      | "type" :: _ => doc := { doc with aliases := doc.aliases ++ [ln] }
      | "proc" :: name :: sig => current := some ⟨ln, name, sig, false, #[]⟩
      | "private" :: "proc" :: name :: sig => current := some ⟨ln, name, sig, true, #[]⟩
      | _ => throw s!"{loc}: expected an import, type, record, or procedure declaration"
  if let some p := current then throw s!"{p.header.location}: procedure '{p.name}' has no 'end'"
  return doc

private def readAt (path : System.FilePath) (site : Option String) (action : IO α) : IO α := do
  try action catch e =>
    throw <| IO.userError ((site.map (· ++ ": ") |>.getD "") ++ s!"cannot load {path}: {e}")

private partial def load (path : System.FilePath) (seen : IO.Ref (List System.FilePath))
    (site : Option String := none) : IO (List (System.FilePath × String)) := do
  let path ← readAt path site (IO.FS.realPath path)
  if (← seen.get).contains path then return []
  seen.modify (path :: ·)
  let source ← readAt path site (IO.FS.readFile path)
  let mut files := [(path, source)]
  for (line, number) in (source.splitOn "\n").zipIdx 1 do
    if let ["import", dep] := tokens line then
      if dep.endsWith ".vive" && (System.FilePath.mk dep).isRelative then
        files := files ++ (← load ((path.parent.getD ".") / dep) seen (some s!"{path}:{number}"))
  return files

/-- A client can acquire the storage package through any relative library import.
    Classification does not parse unrelated Core dialects or execute their code. -/
def usesStorageFile (path : System.FilePath) : IO Bool := do
  let files ← load path (← IO.mkRef [])
  return files.any (fun (_, source) => usesStorage source)

private def procedure (resolve : Resolve) (file : String) (raw : RawProc) : Result Proc := do
  let loc := raw.header.location
  let mut p ← problemAt loc (header resolve loc file raw.name raw.isPrivate raw.sig)
  for ln in raw.body do p ← problemAt ln.location (appendLine resolve p ln)
  if p.body.isEmpty then throw s!"{loc}: empty procedure '{p.name}'"
  if p.labels.any (fun l => l.2 ≥ p.body.size) then throw s!"{loc}: label without an instruction in {p.name}"
  return p

/-- Link each canonical file once, then resolve types, including forward declarations. -/
def readProgram (path : System.FilePath) : IO Program := do
  let sources ← load path (← IO.mkRef [])
  IO.ofExcept <| do
    let files ← sources.mapM fun (path, source) => parseFile path.toString source
    let aliases ← (files.flatMap (·.aliases)).mapM fun ln =>
      problemAt ln.location (parseAlias ln.location ln.words)
    let rawRecords ← (files.flatMap (·.records)).mapM fun ln => do
      let "record" :: name :: fields := ln.words | throw s!"{ln.location}: expected 'record Name field:type …'"
      return (ln.location, ← problemAt ln.location (typeName name), fields)
    let names := rawRecords.map fun (_, name, _) => name
    validateAliases aliases names
    let resolve := resolveType aliases names
    let mut declared := []
    let mut records := []
    for (loc, name, fields) in rawRecords do
      if declared.contains name then throw s!"{loc}: duplicate record '{name}'"
      declared := name :: declared
      records := records ++ [← problemAt loc (recordDecl resolve name fields)]
    let procs ← files.flatMapM fun f => f.procs.mapM (procedure resolve f.path)
    let mut procNames := []
    for p in procs do
      if procNames.contains p.name then throw s!"{p.location}: duplicate procedure '{p.name}'"
      procNames := p.name :: procNames
    return { records, procs }

end Vive.Values
