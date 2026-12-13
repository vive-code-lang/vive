-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage
import Vive.Compiler.Coverage.Load
import Vive.Compiler.Entries

namespace Vive.Compiler.Coverage
open Core

private def FileInput.owned (input : FileInput) : CheckedProc → Bool :=
  match input.evidence with
  | .package .. => ownedByPackage input.root
  | _ => ownedByFile input.root

private def FileInput.resolve (input : FileInput) (name : String) : Result String := do
  if let .standalone src? := input.evidence then
    let members := src?.elim {} (fun s => Entries.published s.toFiles input.root)
    return ← Entries.inFile input.program input.root name members
  let selector := if input.evidence matches .package .. then Entries.packageSelector input.root
    else Proc.name
  Entries.select (input.program.procs.filter input.owned) input.root name selector

/-- Compare only the public C export produced with these pass settings. -/
private def FileInput.external (input : FileInput) (name : String) (passes : List String) :
    Result JsonOutput.Value := do
  let options ← passes.foldlM Optimizer.Options.disable {}
  let key ← input.resolve name
  let p := input.program
  let (graph,_) ← p.prepareRoots key
  let q ← graph.procedure key
  let units := products p graph key options
  let types := Typing.certify graph q.decl.name
  let claims := (renderedExport p graph q types units).toList.map ("renderedExport", ·) ++
    (renderedViews graph q types units).toList.map ("renderedViews", ·) ++
    (renderedHost p graph q units).toList.map ("renderedHost", ·)
  if claims.isEmpty then throw s!"no public export reader for '{name}'"
  let row := JsonOutput.object (entryLabel q.decl ++ [("proofs",JsonOutput.object claims)])
  return JsonOutput.object [("symbol",.string units.request.symbol),("without",JsonOutput.encode passes),
    ("exports",JsonOutput.encode [row])]

/-- Scopes shared by file and project queries. -/
inductive Query where
  | exports
  | entries
  | check (query : CheckQuery)
  | procedure (name : String)
  | external (name : String) (without : List String)

def FileInput.query (input : FileInput) : Query → Result JsonOutput.Value
  | .exports => report input.program none (some input.root) input.evidence
  | .entries => inventory input.program input.owned input.evidence
  | .check query => query.run input.program input.resolve
  | .procedure name => do report input.program (some (← input.resolve name)) none input.evidence
  | .external name passes => input.external name passes

end Vive.Compiler.Coverage
