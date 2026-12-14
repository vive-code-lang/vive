-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.ResultTypes
import Vive.Source.Signature
import Vive.Surface.Frame.Logical.Parameters

namespace Vive.Surface.Frame

def formalName (t : Token) := Identifier.valid (symbolText t) true

def formalSlot : Parse (String × Bool) := do
  return (symbolText (← Surface.take), ← Surface.accept "?")

def slotWord : Parse String := do
  let first ← Surface.peek
  if first.text == "%" then return ← Logical.frameState
  let stops := if first.text == "@" then [",",")"] else [":",",",")"]
  let name ← typeOperand (parseWord stops)
  let ty ← Logical.annotation [")"] (physical := true)
  return ty.elim name (fun t => name ++ ":" ++ t)

/-- A group shares one type and access mode. Each name keeps its own
    vacancy. A bare name, frame or grant occupies one position. -/
def formalSlots (mode : Source.SlotMode) : Parse (List Source.Field) := do
  let first ← Surface.peek
  let next ← Surface.peekAt 1
  let second ← if next.text == "?" then Surface.peekAt 2 else pure next
  unless formalName first && (formalName second || second.text == ":") do
    return [← liftM (Source.Signature.field (← slotWord) mode)]
  let names ← Parser.manyWhile formalName formalSlot
  Surface.expect ":"
  let ty ← Logical.typeWord [",",")"] (physical := true)
  return names.toList.map fun (name,vacant) => Source.Signature.typed name ty vacant mode

def formalFields : Parse (List Source.Field) := do
  let lead ← Surface.peek
  let role ← Logical.parameterMode .inputs
  if role == "take" then
    Surface.syntaxError lead "exit masks or frame states determine custody. Omit 'take' or write `take` to name the input"
  formalSlots (Logical.slotMode role (role == "view"))

/-- Shared inputs keep their lexical types and field openings in the body. -/
abbrev EntryRow := List Source.Field × List Logical.Parameter

def sharedSlot (p : Logical.Parameter) :=
  Source.Signature.typed p.name p.ty (p.mode == "out") (Logical.slotMode p.mode p.mode.isEmpty)

def inputFields (d : PlaceTypes) : Parse EntryRow := do
  let site ← Surface.peek
  let flat := "exit masks and frame states require flat input names. Omit the group prefix"
  if site.text == "<inputs>" then Surface.syntaxError site flat
  if site.text != "<captured>" then return (← formalFields,[])
  let ps ← Logical.capturedGroup d
  if ps.any (fun p => !p.inputPath.isEmpty) then Surface.syntaxError site flat
  return (ps.map sharedSlot,ps)

def readFormals (d : PlaceTypes) : Parse EntryRow := do
  let site ← Surface.peek
  let groups := (← Surface.Parser.parens (inputFields d)).toList
  let roles := groups.flatMap Prod.snd
  if roles.any (·.mode == "take") then
    Surface.syntaxError site "exit masks or frame states determine custody. Use an input signature without 'take'"
  return (groups.flatMap Prod.fst,roles.filter (·.mode != "out"))

open scoped Pass.Recursion in
def readBlock (name : String) : Parse (Array Token) := do
  let start := (← get).pos
  Surface.expect "<indent>"
  let mut depth := 1
  while depth > 0 do
    let t ← Surface.take
    if t.text == "<eof>" then Surface.syntaxError t s!"unterminated body of {name}"
    if t.text == "<indent>" then depth := depth+1
    if t.text == "<dedent>" then depth := depth-1
  let cursor ← get
  let body := cursor.tokens.extract start cursor.pos
  return body.push ((← Surface.peek).toSite.token "<eof>")

end Vive.Surface.Frame
