-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.ResultTypes
import Vive.Source.Signature
import Vive.Surface.Frame.Operands.Words
import Vive.Surface.Frame.TypeNames
import Vive.Surface.Syntax.Lists
import Vive.Surface.Types

namespace Vive.Surface.Frame

/-- Preserve the physical frame and located body until the module's declarations
    have been collected. Core owns the admitted slot types and exit contracts. -/
structure Declaration where
  procedure : Source.Procedure
  header : Source.Line
  body : Array Token
  deriving Inhabited, Repr

/-- The same live inputs must emerge on both edges. The final place becomes
    a word on success. Exit lists may inherit or name the retained inputs. -/
def isValueFrame (frame : Source.Signature) (args : List Source.Formal) : Bool := Id.run do
  let some out := args.getLast? | return false
  unless !out.live && out.type == some "word" && args.length == frame.entry.length &&
      args.dropLast.all (·.live) do return false
  if frame.ok.inheritEntry && frame.ok.fields == [out.name] &&
      frame.err.inheritEntry && frame.err.fields.isEmpty then return true
  let inputs := frame.entry.dropLast.map (·.entryToken)
  let same := fun (edge : Source.Exit) (required : List String) =>
    let fields := Std.HashSet.ofList (frame.exitFields edge)
    fields.size == required.length && required.all fields.contains
  return same frame.ok ((out.name ++ ":word") :: inputs) && same frame.err inputs

def valueInput? : Option String → Option (Ty × ParamMode)
  | some "word" => some (.named "Word",.value)
  | some "bytes" => some (.view .bytes,.view)
  | some "mutbytes" => some (.view .mutableBytes,.edit)
  | some "span" => some (.view .words,.view)
  | _ => none

/-- A value call interprets a physical word in the caller's full-word domain. -/
def valueFunction? (frame : Source.Signature) : Option FunctionType := do
  let fs := frame.formals
  guard (isValueFrame frame fs)
  let mut params := #[]
  let mut modes := #[]
  for f in fs.dropLast do
    let (ty,mode) ← valueInput? f.type
    params := params.push (f.name,ty)
    modes := modes.push mode
  return {params,modes,result := .named "Word"}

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
def bracedBody (name : String) : Parse (Array Token) := do
  let start := (← get).pos
  Surface.expect "{"
  let mut depth := 1
  while depth > 0 do
    let t ← Surface.take
    if t.text == "<eof>" then Surface.syntaxError t s!"unterminated body of {name}"
    if t.text == "{" then depth := depth+1
    if t.text == "}" then depth := depth-1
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

def parseDeclaration (path : String) (file : Option String) : Parse Declaration := do
  let site ← Surface.peek
  Surface.expect "proc"
  let (name,cold) ← procedureName
  let words ← readMasks
  let frame ← liftM <| (Source.Signature.parse words).mapError fun e => s!"{path}:{site.line}:{site.column}: S_SIGNATURE: {name}: {e}"
  let body ← bracedBody name
  return {procedure := ⟨name,frame,cold⟩, header := ⟨site.line, ["proc",name] ++ (if cold then ["cold"] else []) ++ words, file,site.column⟩,
          body}

end Vive.Surface.Frame
