-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Procedure
import Vive.Surface.Frame.Declaration
import Vive.Surface.Frame.Interface.Declaration
import Vive.Surface.Frame.Logical
import Vive.Surface.Frame.Nominal

/-! A braced place declaration contributes Core entries and, for a
    procedure, its retained located body. -/
namespace Vive.Surface.Frame

structure Body extends Logical.ScopedBody where
  logical : Option LogicalExits := none
  deriving Inhabited

structure Entry where
  declaration : Source.Declaration
  body : Option Body := none

def logicalHeader (file : Option String) (modifier : List String) : Parse Logical.Header := do
  let c ← get
  let t ← Surface.peek
  let retained ← Parser.takePrefix (fun head _ => ![";","{","<eof>"].contains head.text)
  let tokens := (modifier.map t.toSite.token).toArray ++ retained
  liftM <| Logical.parseTokens c.path file (tokens.push ((← Surface.peek).toSite.token "<eof>"))
    c.frameHeaders.signatures c.frameHeaders.defaults

def logicalBody (path : String) (h : Logical.Header) : Parse (Array Token) := do
  if h.expression.isEmpty then
    let tokens ← bracedBody h.declaration.procedure.get!.name
    let tokens ← liftM <| Logical.AssignmentRules.braced path tokens
    let tokens ← liftM <| Logical.ResultRules.expand path tokens true
    liftM <| Logical.normalizeBody path (← Logical.InputGroup.bind path h tokens true)
  else
    Surface.expect ";"
    return (← liftM <| h.expressionBody path).tokens

def logicalEntry (file : Option String) (modifier : List String) : Parse Entry := do
  let path := (← get).path
  let h ← logicalHeader file modifier
  let declaration := h.declaration
  if declaration.words.head? == some "foreign" then
    Surface.expect ";"
    return {declaration}
  let tokens ← logicalBody path h
  return {declaration,body := some ⟨{tokens},← liftM h.exits⟩}

def physicalEntry (modifier : List String) (d : Declaration) : Entry :=
  let header := {d.header with content := modifier ++ d.header.words}
  {declaration := {header,procedure := some d.procedure},body := some {tokens := d.body}}

def directiveEntry (file : Option String) (modifier : List String) : Parse Entry := do
  let d ← Data.dataDeclaration file modifier
  if d.words.head? == some "foreign" then
    let binding ← liftM d.foreignBinding
    return {declaration := {d with procedure := some binding.procedure}}
  return {declaration := d}

def visibility (ordinary : Bool) : Parse String := do
  if ← Surface.accept "pub" then return "pub"
  if ← Surface.accept "private" then return "private"
  if ← Surface.accept "policy" then return "policy"
  return if ordinary then "private" else ""

def modifiers (op vis : String) (mobile : Bool) : List String :=
  let pre := if ["private","policy"].contains vis && op != "resource" then [vis] else []
  pre ++ if mobile then ["mobile"] else []

def readEntry (file : Option String) (vis : String) (mobile : Bool) : Parse Entry := do
  let op := (← Surface.peek).text
  let modifier := modifiers op vis mobile
  if op == "fn" then return ← logicalEntry file modifier
  if op == "extern" then return ← logicalEntry file (if vis == "pub" then ["pub"] else [])
  if op == "proc" then return physicalEntry modifier (← parseDeclaration (← get).path file)
  if ["record","struct","packed","resource","variant","type"].contains op && (← Surface.peekAt 1).text != "(" then
    return {declaration := ← Nominal.parse file modifier}
  directiveEntry file (if ["import","bind"].contains op then [] else modifier)

def declarations (file : Option String) (vis : String) (mobile : Bool) : Parse (List Entry) := do
  if Interface.keywords.contains (← Surface.peek).text then
    let ds ← Interface.parse file (vis == "private") (← get).frameHeaders
    return ds.toList.map fun d => {declaration := d}
  return [← readEntry file vis mobile]

def readBatch (file : Option String) (ordinary : Bool) : Parse (List Entry) := do
  let c ← get
  if Logical.implicitHeader c.tokens c.pos then return [← logicalEntry file []]
  let vis ← visibility ordinary
  let mobile ← Surface.accept "mobile"
  declarations file vis mobile

def readEntries (file : Option String) (ordinary : Bool) : Parse (List Entry) := do
  unless (← Surface.peek).text == "signature" do return ← readBatch file ordinary
  let c ← get
  let retained ← Parser.takePrefix (fun t _ => ![";","{","<eof>"].contains t.text)
  let ts := retained.push ((← Surface.peek).toSite.token "<eof>")
  let frameHeaders ← liftM <| Logical.signatureScope c.frameHeaders c.path ts
  modify fun s => {s with frameHeaders}
  Surface.expect ";"
  return []

end Vive.Surface.Frame
