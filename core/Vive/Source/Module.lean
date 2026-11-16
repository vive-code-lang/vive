-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Parser
import Vive.Source.Signature

namespace Vive.Source

structure Line where
  number : Nat
  words : List String
  file : Option String := none
  deriving Inhabited, Repr

def Line.location (ln : Line) := (ln.file.map (· ++ ": ") |>.getD "") ++ s!"line {ln.number}"

def Line.problem (ln : Line) (message : String) : Except String α :=
  .error s!"{ln.location}: {message}"

/-- Core's lexical delimiters are ASCII. Keep UTF-8 source between them
    in place until a token ends. -/
private def tokens (s : String) : List String := scan 0 0 0 false false []
where
  keep (start stop : Nat) (ws : List String) :=
    if start == stop then ws else s.extract ⟨start⟩ ⟨stop⟩ :: ws

  scan (start pos depth : Nat) (quoted escaped : Bool) (ws : List String) : List String :=
    if h : pos < s.utf8ByteSize then
      let c := s.getUtf8Byte pos h
      let next := pos+1
      if quoted then
        scan start next depth (escaped || c != '"'.toNat.toUInt8) (!escaped && c == '\\'.toNat.toUInt8) ws
      else if c == '"'.toNat.toUInt8 then scan start next depth true false ws
      else if c == '#'.toNat.toUInt8 then (keep start pos ws).reverse
      else if depth == 0 && (c == '('.toNat.toUInt8 || c == ')'.toNat.toUInt8) then
        scan next next depth false false ((if c == '('.toNat.toUInt8 then "(" else ")") :: keep start pos ws)
      else if depth == 0 && (c == 32 || c == 9 || c == 13 || c == 10) then
        scan next next depth false false (keep start pos ws)
      else
        let depth := if c == '<'.toNat.toUInt8 then depth+1 else if c == '>'.toNat.toUInt8 then depth-1 else depth
        scan start next depth false false ws
    else (keep start pos ws).reverse
  termination_by s.utf8ByteSize - pos

private def lineEnd (s : String) (i : Nat) : Nat :=
  if h : i < s.utf8ByteSize then
    if s.getUtf8Byte i h == '\n'.toNat.toUInt8 then i else lineEnd s (i+1)
  else i
termination_by s.utf8ByteSize - i

structure Procedure where
  name : String
  frame : Signature
  cold : Bool
  deriving Repr, Inhabited

/-- Labels name the following instruction, including an instruction written
    on the same line. PC assignment happens after the owning lowering expands it. -/
def statement (words : List String) : Option String × List String :=
  match words with
  | head :: tail => if head.endsWith ":" then (some (head.dropRight 1),tail) else (none,words)
  | [] => (none,[])

/-- One complete top-level declaration. Block bodies retain their lexical
    lines; interpretation of a table row, frame field or instruction belongs
    to the declaration which owns it. -/
structure Declaration where
  header : Line
  body : Array Line := #[]
  procedure : Option Procedure := none
  deriving Inhabited

def Declaration.words (d : Declaration) : List String :=
  match d.header.words with
  | "private" :: rest | "policy" :: rest => rest
  | words => words

def Declaration.isPrivate (d : Declaration) := d.header.words.head? == some "private"

structure Module where
  file : Option String
  declarations : Array Declaration := #[]
  dependencies : List String := []
  deriving Inhabited

def Module.imports (m : Module) : List String :=
  m.declarations.toList.filterMap fun d => match d.header.words with
    | ["import", name] => some name
    | _ => none

def parse (source : String) (file : Option String := none) : Except String Module := do
  let mut result : Module := { file }
  let mut current : Option Declaration := none
  for (text, number) in (source.splitOn "\n").zipIdx 1 do
    let words := if current.any (fun d => d.words.head? == some "asm") && text.trimLeft.startsWith "|" then
      ["|", (text.trimLeft.drop 1).trimLeft]
    else tokens text
    if words.isEmpty then continue
    let line := { number, words, file : Line }
    if let some d := current then
      if words == ["end"] then
        result := { result with declarations := result.declarations.push d }
        current := none
      else current := some { d with body := d.body.push line }
    else
      let d : Declaration := { header := line }
      match d.words with
      | "proc" :: name :: raw =>
        let cold := raw.head? == some "cold"
        let signature := if cold then raw.drop 1 else raw
        let frame ← (Signature.parse signature).mapError fun e => s!"{line.location}: {name}: {e}"
        current := some {d with procedure := some ⟨name, frame, cold⟩}
      | "frame" :: _ | "table" :: _ | "asm" :: _ => current := some d
      | _ => result := { result with declarations := result.declarations.push d }
  if let some d := current then
    let kind := if d.words.head? == some "proc" then "procedure" else d.words.head!
    d.header.problem s!"{kind} '{d.words[1]?.getD ""}' has no 'end'"
  return result

private def readAt (path : System.FilePath) (site : Option String) (action : IO α) : IO α := do
  try action catch e =>
    throw <| IO.userError ((site.map (· ++ ": ") |>.getD "") ++ s!"cannot load {path}: {e}")

abbrev Texts := List (String × String)

structure Files where
  texts : Texts := []
  dependencies : Std.HashMap String (List String) := {}
  authored : Std.HashMap String String := {}
  locations : Std.HashMap String (Array Nat) := {}

def Files.sourceTexts (files : Files) : Texts :=
  files.texts.map fun (path, text) => (path, files.authored.getD path text)

/-- Build-selected implementations retain their own canonical origin and import directory. -/
abbrev Implementations := Std.HashMap String String

private def implementation (choices : Implementations) (path : System.FilePath) : System.FilePath :=
  (choices[path.toString]?).elim path System.FilePath.mk

private structure Snapshot extends Files where
  seen : Std.HashSet String := {}

private def isSurface (text : String) := Id.run do
  let mut pos : String.Pos := 0
  while !text.atEnd pos do
    let stop : String.Pos := ⟨lineEnd text pos.byteIdx⟩
    let line := (text.extract pos stop).trimLeft
    if !line.isEmpty && !line.startsWith "#" && !line.startsWith "//" then
      return line.startsWith "module " || line.startsWith "module\t"
    if text.atEnd stop then break
    pos := text.next stop
  return false

private def lowerSurface (snapshot : Snapshot) : IO Files := do
  let ordered := snapshot.texts.reverse
  if snapshot.authored.isEmpty then return {snapshot.toFiles with texts := ordered}
  let relative := System.FilePath.mk "surface/compiler/source_units.py"
  let installed := (← IO.appDir) / "../../../.." / relative
  let fromCore := (← IO.currentDir) / ".." / relative
  let script ← if ← installed.pathExists then pure installed else
    if ← fromCore.pathExists then pure fromCore else pure ((← IO.currentDir) / relative)
  let p ← IO.Process.spawn {cmd := "python3", args := #["-IS",script.toString], stdin := .piped, stdout := .piped, stderr := .piped}
  let (input, p) ← p.takeStdin
  let stdout ← IO.asTask p.stdout.readToEnd .dedicated
  let stderr ← IO.asTask p.stderr.readToEnd .dedicated
  input.putStr (Lean.toJson snapshot.authored.toList).compress
  input.flush
  let status ← p.wait
  let message ← IO.ofExcept stderr.get
  if status != 0 then throw (IO.userError message.trim)
  let data ← IO.ofExcept (Lean.Json.parse (← IO.ofExcept stdout.get))
  let rows : List (String × String × Array Nat) ← IO.ofExcept (Lean.fromJson? data)
  let generated := Std.HashMap.ofList (rows.map fun (path, text, _) => (path,text))
  let locations := Std.HashMap.ofList (rows.map fun (p,_,lines) => (p,lines))
  return {snapshot.toFiles with texts := ordered.map (fun (p,t) => (p,generated.getD p t)), locations}

private partial def visit (path : System.FilePath) (input : Snapshot) (supplied : Std.HashMap String String) (choices : Implementations)
    (site : Option String := none) : IO Snapshot := do
  if input.seen.contains path.toString then return input
  let source ← match supplied[path.toString]? with
    | some text => pure text
    | none => readAt path site (IO.FS.readFile path)
  let mut input := { input with seen := input.seen.insert path.toString, texts := (path.toString, source) :: input.texts }
  if isSurface source then
    return {input with authored := input.authored.insert path.toString source}
  let mut start : String.Pos := 0
  let mut number := 1
  while !source.atEnd start do
    let stop : String.Pos := ⟨lineEnd source start.byteIdx⟩
    let line : Substring := ⟨source, start, stop⟩
    if (line.trimLeft.dropPrefix? "surface ".toSubstring).isSome then
      input := {input with authored := input.authored.insert path.toString source}
    if (line.trimLeft.dropPrefix? "import".toSubstring).isSome then
      if let ["import", dep] := tokens line.toString then
        if dep.endsWith ".vive" || dep.contains '/' then
          let target := (path.parent.getD ".") / dep
          let atLine := some s!"{path}:{number}"
          let child := implementation choices (← readAt target atLine (IO.FS.realPath target))
          let deps := input.dependencies.alter path.toString (fun edges => some (child.toString :: edges.getD []))
          input := {input with dependencies := deps}
          input ← visit child input supplied choices atLine
    if source.atEnd stop then break
    start := source.next stop
    number := number + 1
  return input

/-- Keep canonical origins and source order, even around an import cycle. -/
def loadRoots (paths : List System.FilePath) (supplied : Texts := []) (choices : Implementations := {}) : IO Files := do
  let overlay := Std.HashMap.ofList supplied.reverse
  let mut snapshot : Snapshot := {}
  for path in paths do
    let path ← readAt path none (IO.FS.realPath path)
    snapshot ← visit (implementation choices path) snapshot overlay choices
  lowerSurface snapshot

def load (path : System.FilePath) (supplied : Texts := []) (choices : Implementations := {}) :=
  loadRoots [path] supplied choices

def Files.atSource (files : Files) (path : String) (m : Module) : Module := Id.run do
  let some lines := files.locations[path]? | return m
  let source := fun (ln : Line) => {ln with number := (lines[ln.number-1]?).getD ln.number}
  return {m with declarations := m.declarations.map fun d =>
    {d with header := source d.header, body := d.body.map source}}

def Files.modules (files : Files) : Except String (List Module) :=
  files.texts.mapM fun (path, text) => do
    return { files.atSource path (← parse text (some path)) with dependencies := files.dependencies[path]?.getD [] }

end Vive.Source
