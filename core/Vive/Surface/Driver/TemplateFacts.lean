-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Exports.Labels
import Vive.Compiler.FrameFacts
import Vive.Surface.Driver.SelectionNames
import Vive.Surface.Driver.FrameSignature

namespace Vive.Surface.Driver
open Lean

private def definitionScope (f : Frame.DeclarationFamily) (scope : Source.FileExports)
    (defaults : Frame.StaticWord.Scope) : Frame.StaticWord.Scope :=
  if f.statements && !f.assembly then
    let lexical := Frame.StaticWord.resolve scope.nominals (fun _ => some scope) (fun _ => false) (fun _ _ => none)
    {defaults with lexical? := some lexical}
  else {codes := defaults.codes}

private def fileDefaults (imported : Source.FrameInterface) : Frame.StaticWord.Scope :=
  {codes := .pure (.ok imported.codes), shapes := imported.shapes, aliases := imported.calls.aliasScope}

/-- A definition supplies its own header. Only binding a concrete
    use can decide which of the open operands and branches it selects. -/
def definitionFact (f : Frame.DeclarationFamily) (symbol : String) (labels : SignatureNames)
    (scope : Source.FileExports) (display? : Option Frame.TypeNames := none)
    (names : SelectionNames := {}) (defaults : Frame.StaticWord.Scope := {}) : Except String (Json × List String) := do
  let defaults := definitionScope f scope defaults
  let schema ← templateHeader f (.pure (display?.getD {})) id scope {labels with spell := names.spell} (some defaults)
  let mut row := schema.data.setObjVal! "arithmetic" (toJson f.arithmetic.text)
  row := row.setObjVal! "name" (.str (names.spell symbol))
  if f.assembly || display?.isNone then row := row.setObjVal! "assembly" (toJson f.assembly)
  if f.signature?.isNone then row := row.setObjVal! "scope" (.str "definition")
  return (row,schema.types)

def publicFrameRoots (layouts : Compiler.FrameNames) (modules : List Source.FileExports)
    (templates : List (String × Frame.DeclarationFamily)) (scope : String → Source.FileExports)
    (defaults : String → Source.FileExports → Frame.StaticWord.Scope) : Except String (List String) := do
  let public_ := Core.deferredIndex fun _ => Std.HashSet.ofList (modules.flatMap (·.templates.values))
  let mut roots := []
  for (key,f) in templates do
    if public_.get.contains key then
      let defining := scope f.file
      let values := Thunk.mk fun _ => definitionScope f defining (defaults f.file defining)
      roots := (← signatureRoots f defining values) ++ roots
  if layouts.layouts.isEmpty then return roots
  let slots := layouts.slotTypes (roots ++ modules.flatMap (·.nominals.values))
  return roots ++ typeRoots slots

def fileFrameRoots (layouts : Compiler.FrameNames) (files : Source.Files) : Except String (List String) :=
  let templates := files.names.toList.flatMap fun (file,names) =>
    let defs := files.families.getD file {}
    let groups := (files.frameImports.getD file {}).ownInputs
    names.own.templates.toList.filterMap fun (key,symbol) => (defs[key]? <|> groups[key]?).map (symbol,·)
  publicFrameRoots layouts files.exports.values templates (fun file => (files.names.getD file {}).toFileExports)
    (fun file _ => fileDefaults (files.frameImports.getD file {}))

def definitionFacts (files : Source.Files) (selected : Source.Symbols)
    (display? : Option Frame.TypeNames := none) (qualified : Frame.TypeBindings := {})
    (links : SelectionNames := {}) : Except String (Json × List String) := do
  if selected.isEmpty then return (Json.mkObj [],[])
  let wanted := selected.labels
  let mut rows := []
  let mut roots := []
  for (file,names) in files.names.toList do
    let defs := files.families.getD file {}
    let imported := files.frameImports.getD file {}
    let groups := imported.ownInputs
    let defaults := fileDefaults imported
    let owner? := files.preambles[file]?.bind (·.owner?) <|> (_root_.System.FilePath.mk file).fileStem
    let labels : SignatureNames := {owner?,visible := names.nominals,qualified := .pure qualified}
    for (key,symbol) in names.own.templates.toList do
      let targets := wanted.spellings symbol
      if targets.isEmpty then continue
      let some f := defs[key]? <|> groups[key]? | continue
      let (report,types) ← definitionFact f symbol labels names.toFileExports display? links defaults
      roots := types ++ roots
      for name in targets do rows := (name,report) :: rows
  return (Json.mkObj rows,typeRoots (Analysis.unique roots))

end Vive.Surface.Driver
