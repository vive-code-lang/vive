-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands
import Vive.Source.Syntax

namespace Vive.Surface.Frame

/-- Preserve the physical frame and located body until the module's declarations
    have been collected. Core owns the admitted slot types and exit contracts. -/
structure Declaration where
  procedure : Source.Procedure
  header : Source.Line
  body : Array Token
  deriving Inhabited, Repr

/-- This boundary passes all inputs through on both exits and initializes
    one fresh word on success. Other return frames still need a shared interface. -/
def isValueFrame (frame : Source.Signature) (args : List Source.Formal) := Id.run do
  let some out := args.getLast? | return false
  return !out.live && out.type == some "word" && frame.ok.inheritEntry && frame.ok.fields == [out.name] &&
    frame.err.inheritEntry && frame.err.fields.isEmpty && args.length == frame.entry.length && args.dropLast.all (·.live)

private def parameters : Parse (List String) := do
  Surface.expect "("
  let mut args := #[]
  unless ← Surface.accept ")" do
    repeat
      let t ← Surface.peek
      let next ← Surface.peekAt 1
      if t.text == "val" && !(["?",":",",",")"].contains next.text) then
        discard Surface.take
        args := args.push "val"
      args := args.push (← parseWord [",",")"])
      unless ← Surface.accept "," do break
    Surface.expect ")"
  return args.toList

private def clause (words : List String) := if words.isEmpty then ["-"] else words

def parseDeclaration (path : String) (file : Option String) : Parse Declaration := do
  let site ← Surface.peek
  Surface.expect "proc"
  let first ← Surface.peek
  let name ← if first.text == "cold" then do
    discard Surface.take
    let tail ← if (← Surface.peek).text == "<" then parseWord ["cold","("] else pure ""
    pure ("cold" ++ tail)
  else parseWord ["cold","("]
  let cold ← Surface.accept "cold"
  let args ← parameters
  Surface.expect "ok"
  let yes ← parseArguments
  Surface.expect "err"
  let no ← parseArguments
  let words := ["in"] ++ clause args ++ ["ok"] ++ clause yes ++ ["err"] ++ clause no
  let frame ← liftM <| (Source.Signature.parse words).mapError fun e => s!"{path}:{site.line}:{site.column}: S_SIGNATURE: {name}: {e}"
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
  return {procedure := ⟨name,frame,cold⟩, header := ⟨site.line, ["proc",name] ++ (if cold then ["cold"] else []) ++ words, file,site.column⟩,
          body := body.push ((← Surface.peek).toSite.token "<eof>")}

end Vive.Surface.Frame
