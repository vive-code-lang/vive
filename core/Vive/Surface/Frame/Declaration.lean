-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.ResultTypes
import Vive.Source.Signature
import Vive.Surface.Frame.Operands.Words
import Vive.Surface.Frame.TypeNames
import Vive.Surface.Syntax.Lists

namespace Vive.Surface.Frame

def formalName (t : Token) := Identifier.valid (symbolText t) true

def formalSlot : Parse String := do
  let name := symbolText (← Surface.take)
  return if ← Surface.accept "?" then name ++ "?" else name

/-- A second name starts a typed group. Otherwise the whole operand
    can be a single place, a frame reference or a capability. -/
def formalSlots : Parse (List String) := do
  let first ← Surface.peek
  let next ← Surface.peekAt 1
  let second ← if next.text == "?" then Surface.peekAt 2 else pure next
  unless formalName first && formalName second do return [← typeOperand (parseWord [",",")"])]
  let names ← Parser.manyWhile formalName formalSlot
  Surface.expect ":"
  let ty ← typeOperand (parseWord [",",")"])
  return names.toList.map (fun name => name ++ ":" ++ ty)

/-- A field named after a marker keeps its own spelling when the
    next token gives it a type, vacancy or delimiter. -/
def formalMode? (word next : String) : Option Source.SlotMode :=
  if ["?",":",",",")"].contains next then none else Source.SlotMode.marker? word

def formalWords : Parse (List (Source.SlotMode × String)) := do
  let mode := formalMode? (← Surface.peek).text (← Surface.peekAt 1).text
  if mode.isSome then discard Surface.take
  return (← formalSlots).map (mode.getD .place, ·)

def readFormals : Parse (List (Source.SlotMode × String)) := do
  return (← Surface.Parser.parens formalWords).toList.flatten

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

def readMasks : Parse (List String) := do
  let args ← readFormals
  Surface.expect "ok"
  let yes ← parseArguments
  Surface.expect "err"
  let no ← parseArguments
  let inputs := args.flatMap fun (mode,slot) => mode.words slot
  let words := Source.Signature.words inputs yes no (args.any (·.1.explicitAccess))
  return words.map (TypeNames.mapSlot TypeNames.expandNotation)

end Vive.Surface.Frame
