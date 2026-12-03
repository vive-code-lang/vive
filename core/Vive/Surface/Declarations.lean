-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Items
import Vive.Source.Targets

namespace Vive.Surface

structure ModuleParts where
  values : ParsedModule
  places : Frame.Pending

namespace Parser
open scoped Pass.Recursion

/-- Collect the value declarations in order while threading the separate
place unit. A declaration owned by the frame reader updates the state only. -/
@[specialize] def collect (more : Token → Bool) (initial : β) (read : β → Parse (Option α × β)) :
    Parse (Array α × β) := do
  let mut state := initial
  let mut xs := #[]
  while more (← peek) do
    let (value,updated) ← read state
    state := updated
    if let some x := value then xs := xs.push x
  return (xs,state)

def importStep (file : Option String) (mixed : Bool) (places : Frame.Pending) :
    Parse (Option ImportDecl × Frame.Pending) := do
  if mixed && (← peekAt 1).text.startsWith "\"" then
    return (none,← Frame.readDeclaration places true)
  let site ← peek
  let decl ← importDecl
  unless mixed do return (some decl,places)
  let line : Source.Line := ⟨site.line,["import",decl.path.text,"as",decl.alias.text],file,site.column⟩
  return (some decl,places.add {header := line})

def readImports (file : Option String) (mixed : Bool) : Parse (Array ImportDecl × Frame.Pending) :=
  collect (·.text == "import") {unit := {file},ordinary := true} (importStep file mixed)

def readPlace (places : Frame.Pending) (used : Std.HashSet String) : Parse (Frame.Pending × Std.HashSet String) := do
  let cursor ← get
  let first := places.unit.declarations.size
  let places ← Frame.readDeclaration places true
  let mut seen := used
  for i in [first:places.unit.declarations.size] do
    let d := places.unit.declarations[i]!
    let some n := (d.procedure.map (Source.Targets.name ·.name)) <|> Frame.TypeNames.declared? d | continue
    if seen.contains n then duplicate cursor.tokens[cursor.pos]! s!"duplicate declaration {n}"
    seen := seen.insert n
  return (places,seen)

def itemStep (path : String) (role : ModuleRole) (mixed scalarRecords : Bool)
    (state : Frame.Pending × Std.HashSet String) : Parse (Option Decl × (Frame.Pending × Std.HashSet String)) := do
  let (places,seen) := state
  let c ← get
  if mixed && Frame.placeDeclaration c.tokens c.pos scalarRecords then
    return (none,← readPlace places seen)
  let (decl,updated) ← valueItem path role seen
  return (some decl,(places,updated))

def readItems (path : String) (role : ModuleRole) (mixed : Bool) (initial : Frame.Pending) :
    Parse (Array Decl × Frame.Pending) := do
  let scalarRecords := (← get).tokens.any (fun t => ["domain","sum"].contains t.text)
  let (decls,places,_) ← collect (·.text != "<eof>") (initial,{"Bool"}) (itemStep path role mixed scalarRecords)
  return (decls,places)

def readParts (path : String) (role : ModuleRole) (file : Option String) (mixed : Bool) : Parse ModuleParts := do
  expect "module"
  let name ← reference; expect ";"
  let (imports,frames) ← readImports file mixed
  if mixed || !imports.isEmpty || role == .implementation then modify fun c => {c with collectedCalls := some []}
  let (declarations,places) ← readItems path role mixed frames
  let c ← get
  let values := {name,imports,declarations,statementHeads := c.statementHeads,
                 calledValues := c.collectedCalls.getD [] : ParsedModule}
  return {values,places}

def parseParts (path : String) (tokens : Array Token) (role : ModuleRole) (file : Option String) (mixed : Bool) :
    Except String ModuleParts := do
  return (← Pass.finish (readParts path role file mixed) {path,tokens,recordHeads := true}).1

def valueTokens (path source : String) (places := false) : Except String (Array Token) := do
  match lex path source 1 with
  | .ok ts => pure ts
  | .error e => do
    let ts ← lexMixed path source 1
    unless ts.any (·.text == "proc") || (places && Frame.typedHeads ts) do throw e
    pure ts

end Parser
open Parser

def parseModule (path source : String) (role : ModuleRole := .source) : Except String ParsedModule := do
  return (← parseParts path (← valueTokens path source) role (some path) false).values

def readModuleParts (path source : String) (file : Option String := none) (role : ModuleRole := .source) :
    Except String ModuleParts := do
  if Frame.explicitModule source then
    let (name,places) ← Frame.readModule path source file
    return {values := {name := (Site.atPosition 1 1).token name,imports := #[],declarations := #[]},places}
  parseParts path (← lexFrame path source 1) role file true

/-- Classify and parse a captured file from the same token stream. -/
def readGraphUnit (label source file : String) : Except String (ParsedModule × Option Frame.Pending) := do
  if Frame.explicitModule source then
    let p ← readModuleParts label source (some file)
    return (p.values,some p.places)
  let ts ← valueTokens label source true
  let typed := Frame.typedHeads ts
  let p ← parseParts label ts .source (some file) typed
  let frame := {p.places with sourceModule := some p.values.name.text}
  return (p.values,if typed then some frame else none)

end Vive.Surface
