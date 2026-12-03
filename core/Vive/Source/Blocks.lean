-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows
import Vive.Source.Procedure
import Vive.Core.ByteLiterals
import Vive.Surface.Frame.TypeNames
import Vive.Surface.Frame.Projection

/-! Group physical rows into declarations and their bodies. A module
    containing embedded Surface or logical declarations also uses
    this reader for its ordinary rows. -/
namespace Vive.Source.Blocks

/-- Offset zero begins the first row. Each endpoint counts elements of the
    declared width, including every decoded byte of a u8 string. -/
def finishBlock (result : Module) (d : Declaration) : Except String Module := do
  let ["table",name,width,"offsets",index,indexWidth] := d.words |
    return {result with declarations := result.declarations.push d}
  let mut count := 0
  let mut endpoints := #[{d.header with content := ["0"]}]
  for row in d.body do
    for item in row.words do
      if width == "u8" && item.startsWith "\"" then
        let bytes ← (Core.ByteLiterals.decode item).mapError fun msg => s!"{row.location}: {msg}"
        count := count + bytes.size
      else count := count + 1
    endpoints := endpoints.push {row with content := [toString count]}
  let header := fun n w => {d.header with content := (if d.isPrivate then ["private"] else []) ++ ["table",n,w]}
  let tables := result.declarations.push {d with header := header name width}
  return {result with declarations := tables.push {header := header index indexWidth, body := endpoints}}

structure State where
  result : Module
  current : Option Declaration := none
  shapes : Surface.Frame.RecordShapes := {}
  framePlaces : Std.HashMap String (List Formal) := {}

def framePlace (text : String) : Except String Formal := do
  let field ← SourceSlots.parse text
  let type := match field.kind with
    | .word => some "word" | .owner => some "owner" | .vacant => none
  return {name := field.name, type, live := false}

def State.publish (s : State) (d : Declaration) : State :=
  {s with result := {s.result with declarations := s.result.declarations.push d}}

def State.header (s : State) (types : Surface.Frame.TypeNames) (line : Line) : Except String State := do
  let d := types.declaration {header := line}
  let s := {s with shapes := s.shapes.add d.words}
  match d.words with
  | "foreign" :: _ | "method" :: _ =>
    let proc ← d.parseProcedure
    return s.publish (types.declaration {d with procedure := some proc})
  | "proc" :: _ =>
    let d := {d with procedure := some (← d.parseProcedure)}
    return {s with current := some (types.declaration d)}
  | "frame" :: name :: fields =>
    let places ← fields.mapM framePlace
    return {s with framePlaces := s.framePlaces.insert name places, current := some d}
  | "table" :: _ => return {s with current := some d}
  | "asm" :: _ =>
    let d := {d with procedure := some (← d.parseAssembly)}
    return {s with current := some (types.declaration d)}
  | _ => return s.publish d

def State.add (s : State) (types : Surface.Frame.TypeNames) (line : Line) : Except String State := do
  if line.words.isEmpty then return s
  let some d := s.current | return ← s.header types line
  if line.words == ["end"] then
    let result ← finishBlock s.result (types.coreBody d)
    return {s with result, current := none}
  return {s with current := some {d with body := d.body.push line}}

def instruction (current : Option Declaration) (file : Option String) (row : Rows.Row) : Line :=
  let slice := row.slice
  let words := if current.any (fun d => d.words.head? == some "asm") && slice.trimLeft.front == '|' then
    ["|", ((slice.trimLeft.drop 1).trimLeft).toString]
  else lineTokens slice
  {number := row.number, content := .text words, file}

def State.read (s : State) (types : Surface.Frame.TypeNames) (file : Option String) (row : Rows.Row) :=
  s.add types (instruction s.current file row)

def State.finished (s : State) : Except String Module := do
  if let some d := s.current then
    let kind := if d.words.head? == some "proc" then "procedure" else d.words.head!
    d.header.problem s!"{kind} '{d.words[1]?.getD ""}' has no 'end'"
  return s.result

end Vive.Source.Blocks
