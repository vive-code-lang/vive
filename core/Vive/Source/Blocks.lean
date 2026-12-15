-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.HeaderKinds
import Vive.Source.LineLexer
import Vive.Source.AssemblyText
import Vive.Source.Procedure
import Vive.Source.TableOffsets
import Vive.SourceSlots
import Vive.Surface.Frame.TypeNames

/-! Group physical rows into declarations and their bodies. A module
    containing embedded Surface or logical declarations also uses
    this reader for its ordinary rows. -/
namespace Vive.Source.Blocks

/-- Offset zero begins the first row. Each endpoint counts elements of the
    declared width, including every decoded byte of a u8 string. -/
def finishBlock (result : Module) (d : Declaration) : Except String Module := do
  let ["table",name,width,"offsets",index,indexWidth] := TableOffsets.arguments d |
    return {result with declarations := result.declarations.push d}
  let endpoints ← TableOffsets.build width d
  let header := fun n w => {d.header with content := (if d.isPrivate then ["private"] else []) ++ ["table",n,w]}
  let tables := result.declarations.push {d with header := header name width, tableType? := some (.rows index indexWidth)}
  return {result with declarations := tables.push {header := header index indexWidth, body := endpoints}}

structure State where
  result : Module
  current : Option Declaration := none

def State.publish (s : State) (d : Declaration) : State :=
  {s with result := {s.result with declarations := s.result.declarations.push d}}

/-- A frame publishes its name separately from field access. -/
def declaration (line : Line) : Declaration :=
  let public_ := line.words matches "pub" :: "frame" :: _ :: _
  {header := if public_ then {line with content := .text line.words.tail} else line, exported := public_}

def State.header (s : State) (types : Surface.Frame.TypeNames) (line : Line)
    (capture : Option Procedure := none) : Except String State := do
  let d := declaration line
  let worker (body asm : Bool) : Except String State := do
    -- Assembly admits a stricter signature than declaration lookup.
    let proc ← if asm then do
        let p ← d.parseAssembly
        pure (capture.getD p)
      else match capture with
        | some p => .ok p
        | none => d.parseProcedure
    let d := types.declaration {d with procedure := some proc}
    return if body then {s with current := some d} else s.publish d
  match d.words with
  | "extern" :: _ | "method" :: _ => worker false false
  | "proc" :: _ => worker true false
  | "frame" :: _ :: fields =>
    (forM fields (fun w => discard (SourceSlots.parse w))).mapError fun e => s!"{line.location}: {e}"
    return {s with current := some d}
  | "asm" :: _ => worker true true
  | _ => return s.publish (types.declaration d)

def State.add (s : State) (types : Surface.Frame.TypeNames) (line : Line)
    (capture : Option Procedure := none) : Except String State := do
  if line.words.isEmpty then return s
  let some d := s.current | return ← s.header types line capture
  if line.words == ["end"] then
    if d.words.head? == some "frame" then line.problem "dedent to end a frame"
    let result ← finishBlock s.result (types.coreBody d)
    return {s with result, current := none}
  return {s with current := some {d with body := d.body.push line}}

def instruction (current : Option Declaration) (file : Option String) (row : Rows.Row) : Line :=
  let slice := row.slice
  let words := if current.any (fun d => d.words.head? == some "asm") && slice.trimLeft.front == '|' then
    ["|", AssemblyText.text (slice.trimLeft.drop 1)]
  else if current.isNone then visibleHeader (lineTokens slice)
  else lineTokens slice
  {number := row.number, content := .text words, file}

/-- The next declaration can go through a different reader, so publish
    the complete layout on its last row, even at the end of the file. -/
def frameEnd (r : Rows.Row) :=
  let text := r.slice.str
  r.after.byte >= text.utf8ByteSize || Rows.topLevel (r.after.row text).slice

@[inline] def State.dedent (s : State) (r : Rows.Row) : State :=
  match s.current with
  | some d => if d.words.head? == some "frame" && frameEnd r then
      {s.publish d with current := none} else s
  | none => s

def State.read (s : State) (types : Surface.Frame.TypeNames) (file : Option String) (row : Rows.Row)
    (issue : Line → Except String Line := pure) (capture : Option Procedure := none) :=
  let line := instruction s.current file row
  if s.current.isNone && row.slice.front.isWhitespace && !line.words.isEmpty then
    line.problem "start a declaration at column 1"
  else (issue line >>= fun w => s.add types w capture).map (·.dedent row)

def State.finished (s : State) : Except String Module := do
  if let some d := s.current then
    let kind := if d.words.head? == some "proc" then "procedure" else d.words.head!
    d.header.problem s!"{kind} '{d.words[1]?.getD ""}' has no 'end'"
  return s.result

end Vive.Source.Blocks

