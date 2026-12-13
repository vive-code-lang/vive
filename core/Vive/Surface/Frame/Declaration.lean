-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.ResultTypes
import Vive.Source.Signature
import Vive.Surface.Frame.Logical.Parameters

namespace Vive.Surface.Frame

def formalName (t : Token) := Identifier.valid (symbolText t) true

def formalSlot : Parse (String × Bool) := do
  return (symbolText (← Surface.take), ← Surface.accept "?")

def slotWord : Parse String := do
  if (← Surface.peek).text == "%" then Logical.frameState
  else return TypeNames.mapSlot TypeNames.expandNotation (← typeOperand (parseWord [",",")"]))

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
  let ty ← Logical.typeWord [",",")"]
  return names.toList.map fun (name,vacant) => Source.Signature.typed name ty vacant mode

/-- A field named after a marker keeps its own spelling when the
    next token gives it a type, vacancy or delimiter. -/
def formalMode? (word next : String) : Option Source.SlotMode :=
  if ["?",":",",",")"].contains next then none else Source.SlotMode.marker? word

def formalFields : Parse (List Source.Field) := do
  let mode := formalMode? (← Surface.peek).text (← Surface.peekAt 1).text
  if mode.isSome then discard Surface.take
  formalSlots (mode.getD .place)

def readFormals : Parse (List Source.Field) := do
  return (← Surface.Parser.parens formalFields).toList.flatten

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
