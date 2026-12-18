-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Indented
import Vive.Source.Signature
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
  callbackTokens : Array Token := #[]
  /-- Additional physical rows consumed before the indented body. -/
  trailing : Nat := 0
  bodyRange? : Option Source.Rows.BodyRange := none
  binders : List (String × Site) := []
  instructions : Bool := false
  inputGroups : Source.InputGroups := ((declaration.procedure.bind (·.frame.logical)).getD {}).inputGroups
  declared : List Parameter := inputs
  added : List Parameter := []
  headers : HeaderScope := {}
  arithmetic : ArithmeticMode := .checked
  qualifier : String := ""
  deriving Inhabited

def access (exported : Bool) : Parse (List String) := do
  unless exported do return ["private"]
  if ← Surface.accept "policy" then return ["policy"]
  return []

def sourceDeclaration (file : Option String) (site : Token) (vis : List String) (n : String)
    (cold : Bool) (frame : Source.Signature) : Source.Declaration :=
  let pre := vis ++ ["proc",n] ++ (if cold then ["cold"] else [])
  {header := ⟨site.line,pre,file,site.column⟩,procedure := some ⟨n,frame,cold⟩}

def stateClause (kw : String) : Parse (List String) := do
  if (← Surface.peekAt 1).text == "{" then return ["="]
  if ← Surface.accept kw then return ← frameStates
  return ["="]

/-- Exit masks and named transitions share the same slot contract. -/
def frameExit (masked : Bool) (keyword marker : String) : Parse Source.Exit := do
  let names ← if masked then do
    Surface.expect keyword
    pure (← Surface.Parser.parens slotWord).toList
  else stateClause marker
  return Source.Signature.mask names

def physicalHeader (file : Option String) (site : Token) (vis : List String) (n : String)
    (cold masked : Bool) (defaults : PlaceTypes) : Parse Header := do
  let row ← readFormals defaults
  let ok ← frameExit masked "ok" "->"
  let err ← frameExit masked "err" "!"
  let spawn? ← spawnBound
  Surface.expect "<eof>"
  return {declaration := sourceDeclaration file site vis n cold {entry := row.1,ok,err,spawn?},
          inputs := row.2, outputs := [], failure := [], expression := #[]}

def expressionTail : Parse (Array Token) := do
  let marker ← Surface.take
  Surface.requireLexical marker
  if marker.text == "<eof>" then return #[]
  unless bodyMarkers.contains marker.text do
    Surface.syntaxError marker "expected an indented body or '=> expression'"
  let c ← get
  return c.tokens.extract c.pos (c.tokens.size-1)

def Schema.header (schema : Schema) (file : Option String) (site : Token) (vis : List String) (n : String)
    (cold : Bool) : Parse Header := do
  schema.validate site
  let frame := schema.enrich schema.frame
  return {declaration := sourceDeclaration file site vis n cold frame,
          declared := schema.declared, added := schema.added,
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

def headerBody (file : Option String) (site : Token) (vis : List String) (n : String)
    (cold : Bool) (defaults : PlaceTypes) (kind : Token) : Parse Header := do
  let c ← get
  let after := if kind.text == "fn" then none else afterInputs? c.tokens c.pos
  let masked := after.any fun i => c.tokens[i]?.any (·.text == "ok")
  if masked || c.tokens.any (·.text == "%") (c.pos+1) (after.getD (c.pos+2)) then
    checkKind kind true
    return ← physicalHeader file site vis n cold masked defaults
  Surface.expectKeyword "("
  portHeader file site vis n cold defaults kind

@[inline] def declaredParams (path : String) (site : Token) (name : String) : Except String (List String) :=
  if name.contains '<' then
    match Core.declaredProc name with
    | .ok d => .ok d.params
    | .error why => failAt path site.toSite "S_TYPE" why
  else .ok []

def shadowTypes (params : List (String × Site)) (types? : Option TypeLookup) :=
  if params.isEmpty then types? else types?.map (TypeLookup.shadow params)

/-- The name supplies the binder for the slots and the procedure body.
    A shared signature supplies roles only while reading those slots. -/
@[specialize] def parseHeader (file : Option String) (scope : HeaderScope)
    (roles : PlaceTypes → PlaceTypes) (exported := false) : Parse Header := do
  let site ← Surface.peek
  let vis ← access exported
  let kind ← Surface.take
  let (n,cold) ← procedureName
  let initial ← get
  let params ← liftM <| declaredParams initial.path site n
  let defaults := scope.defaults.bindParams params
  let binders := headerBinders initial site.toSite params
  modify fun s => {s with typeName? := shadowTypes binders initial.typeName?, typeParams := defaults.parameters,
                          signatureTypes? := bindSignature? initial defaults}
  let h ← headerBody file site vis n cold (roles defaults) kind
  modify fun s => {initial with pos := s.pos}
  return {h with binders,headers := {scope with defaults}}

end Vive.Surface.Frame.Logical
