-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Items
import Vive.Surface.Frame.ValueRecords
import Vive.Source.Targets

namespace Vive.Surface

structure ModuleParts where
  values : ParsedModule
  places : Frame.Pending

namespace Parser
open scoped Pass.Recursion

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

def placeName? (d : Source.Declaration) : Option String :=
  d.procedure.map (Source.Targets.name ·.name) <|> Frame.TypeNames.declared? d

def claimPlace (site : Token) (seen : Std.HashSet String) (entry : Frame.Entry) : Parse (Std.HashSet String) := do
  let some n := placeName? entry.declaration | return seen
  if seen.contains n then duplicate site s!"duplicate declaration {n}"
  return seen.insert n

def readPlace (places : Frame.Pending) (used : Std.HashSet String) : Parse (Frame.Pending × Std.HashSet String) := do
  let site ← peek
  let entries ← Frame.readEntries places.unit.file true
  let names ← entries.foldlM (claimPlace site) used
  return (places.addEntries entries,names)

def itemStep (path : String) (role : ModuleRole) (mixed : Bool) (records : Thunk Frame.RecordChoices)
    (state : Frame.Pending × Std.HashSet String) : Parse (Option Decl × (Frame.Pending × Std.HashSet String)) := do
  let (places,seen) := state
  let c ← get
  if mixed && Frame.placeItem c.tokens c.pos records then
    return (none,← readPlace places seen)
  let (decl,updated) ← valueItem path role seen
  return (some decl,(places,updated))

def readItems (path : String) (role : ModuleRole) (mixed : Bool) (initial : Frame.Pending) :
    Parse (Array Decl × Frame.Pending) := do
  let tokens := (← get).tokens
  let records := Thunk.mk fun _ => Frame.recordChoices tokens
  let (decls,places,_) ← collect (·.text != "<eof>") (initial,{"Bool"}) (itemStep path role mixed records)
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
    unless Frame.hasPlaceHead ts places do throw e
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

/-- Classify and parse a file from one token stream. Standalone frames
    carry the source module name. In a package the manifest assigns it. -/
def readModuleFile (label source file : String) (role : ModuleRole) :
    Except String (ParsedModule × Option Frame.Pending) := do
  if Frame.explicitModule source then
    let p ← readModuleParts label source (some file) role
    return (p.values,some p.places)
  -- A manifest selects typed declarations only under a named module header.
  let standalone := role == .source
  let places := standalone || (Preamble.name? source false).isSome
  let ts ← valueTokens label source places
  let typed := places && Frame.typedHeads ts
  let p ← parseParts label ts role (some file) typed
  let frame := if standalone then {p.places with sourceModule := some p.values.name.text} else p.places
  return (p.values,if typed then some frame else none)

def readGraphUnit (label source file : String) : Except String (ParsedModule × Option Frame.Pending) :=
  readModuleFile label source file .source

end Vive.Surface
