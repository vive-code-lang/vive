-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature
import Vive.Source.Signature.Render
import Vive.Surface.Frame.Declaration
import Vive.Surface.Frame.Logical.Schema
import Vive.Surface.Frame.Codes.Data

/-! Assemble a logical procedure from its declared frame states or
    individually typed places. -/
namespace Vive.Surface.Frame.Logical

structure Header where
  declaration : Source.Declaration
  outputs : List Parameter
  failure : List String
  inputs : List Parameter
  expression : Array Token
  /-- Additional physical rows consumed before the indented body. -/
  trailing : Nat := 0
  instructions : Bool := false
  masked : Bool := false
  codeNames : List CodeSelection := []
  inputGroups : Source.InputGroups := ((declaration.procedure.bind (·.frame.logical)).getD {}).inputGroups
  headers : HeaderScope := {}
  arithmetic : ArithmeticMode := .checked
  qualifier : String := ""
  deriving Inhabited

def access (exported : Bool) : Parse (List String) := do
  unless exported do return ["private"]
  if ← Surface.accept "policy" then return ["policy"]
  return []

def sourceDeclaration (file : Option String) (site : Token) (vis : List String) (n : String)
    (cold : Bool) (words : List String) (frame : Source.Signature) : Source.Declaration :=
  let pre := vis ++ ["proc",n] ++ (if cold then ["cold"] else [])
  {header := ⟨site.line,pre ++ words,file,site.column⟩,procedure := some ⟨n,frame,cold⟩}

def stateClause (kw : String) : Parse (List String) := do
  if (← Surface.peekAt 1).text == "{" then return ["="]
  if ← Surface.accept kw then return ← frameStates
  return ["="]

def stateWords : Parse (List String) := do
  Surface.expect "("
  let entry ← frameStates
  Surface.expect ")"
  let ok ← stateClause "->"
  let err ← stateClause "!"
  return ["in"] ++ entry ++ ["ok"] ++ ok ++ ["err"] ++ err

def physicalHeader (file : Option String) (site : Token) (vis : List String) (n : String)
    (cold masked : Bool) : Parse Header := do
  let words ← (if masked then readMasks else stateWords)
  let spawn? ← spawnBound
  Surface.expect "<eof>"
  let frame ← liftM <| Source.Signature.parse words
  let frame := {frame with spawn?}
  return {declaration := sourceDeclaration file site vis n cold frame.render frame,
          masked, inputs := [], outputs := [], failure := [], expression := #[]}

def expressionTail : Parse (Array Token) := do
  let marker ← Surface.take
  if marker.text == "<eof>" then return #[]
  unless bodyMarkers.contains marker.text do
    Surface.syntaxError marker "expected an indented body or '=> expression'"
  let c ← get
  return c.tokens.extract c.pos (c.tokens.size-1)

def Schema.header (schema : Schema) (file : Option String) (site : Token) (vis : List String) (n : String)
    (cold : Bool) : Parse Header := do
  schema.validate site
  let frame := schema.enrich schema.frame
  return {declaration := sourceDeclaration file site vis n cold frame.render frame,
          inputs := schema.inputs, outputs := schema.outputs, failure := schema.failure, expression := ← expressionTail}

def checkKind (kind : Token) (physical : Bool) : Parse Unit := do
  let expected := if physical then "proc" else "fn"
  unless kind.text == expected || kind.text == "signature" do
    let layout := if physical then "explicit frame slots or states" else "ordinary inputs and results"
    Surface.syntaxError kind s!"use '{expected}' to declare {layout}"

def portHeader (file : Option String) (site : Token) (vis : List String) (n : String)
    (cold : Bool) (defaults : PlaceTypes) (kind : Token) : Parse Header := do
  let schema := (← readPorts defaults).schema defaults
  checkKind kind (schema.declared.any (·.mode == "out"))
  schema.header file site vis n cold

def parseHeader (file : Option String) (defaults : PlaceTypes) (exported := false) : Parse Header := do
  let site ← Surface.peek
  let vis ← access exported
  let kind ← Surface.take
  let (n,cold) ← procedureName
  let c ← get
  let masked := kind.text != "fn" && hasMasks c.tokens c.pos
  if masked || (← Surface.peekAt 1).text == "%" then
    checkKind kind true
    return ← physicalHeader file site vis n cold masked
  Surface.expect "("
  portHeader file site vis n cold defaults kind

end Vive.Surface.Frame.Logical
