-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature
import Vive.Source.Signature.Render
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
  codeNames : List CodeSelection := []
  inputGroups : Source.InputGroups := ((declaration.procedure.bind (·.frame.logical)).getD {}).inputGroups
  headers : HeaderScope := {}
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

def spawnBound : Parse (Option Bool) := do
  unless ← Surface.accept "!" do return none
  Surface.expect "{"
  let allow ← Surface.accept "spawn"
  unless ← Surface.accept "}" do
    Surface.parseError (← Surface.peek) "S_EFFECT" "expected !{spawn} or !{}"
  return some allow

def stateHeader (file : Option String) (site : Token) (vis : List String) (n : String) (cold : Bool) : Parse Header := do
  let entry ← frameStates
  Surface.expect ")"
  let ok ← stateClause "->"
  let err ← stateClause "!"
  let spawn? ← spawnBound
  Surface.expect "<eof>"
  let words := ["in"] ++ entry ++ ["ok"] ++ ok ++ ["err"] ++ err
  let frame ← liftM <| Source.Signature.parse words
  let frame := {frame with spawn?}
  return {declaration := sourceDeclaration file site vis n cold frame.render frame,
          inputs := [], outputs := [], failure := [], expression := #[]}

def expressionTail : Parse (Array Token) := do
  if bodyMarkers.contains (← Surface.peek).text then
    discard Surface.take
    let c ← get
    return c.tokens.extract c.pos (c.tokens.size-1)
  Surface.expect "<eof>"
  return #[]

def Schema.header (schema : Schema) (file : Option String) (site : Token) (vis : List String) (n : String)
    (cold : Bool) : Parse Header := do
  schema.validate site
  let frame := {schema.enrich schema.frame with spawn? := ← spawnBound}
  return {declaration := sourceDeclaration file site vis n cold frame.render frame,
          inputs := schema.inputs, outputs := schema.outputs, failure := schema.failure, expression := ← expressionTail}

def portHeader (file : Option String) (site : Token) (vis : List String) (n : String)
    (cold : Bool) (defaults : PlaceTypes) : Parse Header := do
  let schema := (← readPorts defaults).schema defaults
  schema.header file site vis n cold

def parseHeader (file : Option String) (defaults : PlaceTypes) (exported := false) : Parse Header := do
  let site ← Surface.peek
  let vis ← access exported
  Surface.expect "fn"
  let (n,cold) ← procedureName
  Surface.expect "("
  if (← Surface.peek).text == "%" then return ← stateHeader file site vis n cold
  portHeader file site vis n cold defaults

end Vive.Surface.Frame.Logical
