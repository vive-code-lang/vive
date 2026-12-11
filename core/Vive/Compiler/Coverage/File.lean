-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage

namespace Vive.Compiler.Coverage
open Core

private def FileInput.owned (input : FileInput) : CheckedProc → Bool :=
  match input.evidence with
  | .package .. => ownedByPackage input.root
  | _ => ownedByFile input.root

private def FileInput.resolve (input : FileInput) (name : String) : Result String := do
  if input.evidence matches .standalone _ then
    let q ← input.program.procedure name
    unless input.owned q || publicEntry input.evidence (some input.root) q do
      throw s!"procedure '{name}' is outside the public interface of '{input.root}'"
    return name
  let candidates := input.program.procs.filter fun q =>
    input.owned q && (q.decl.name == name || q.decl.sourceName == name)
  let [entry] := candidates | do
    let kind := if input.evidence matches .package .. then "root package member" else "Surface entry"
    throw s!"unknown or ambiguous {kind} '{name}'"
  return entry.decl.name

/-- Compare only the public C export produced with these pass settings. -/
private def FileInput.external (input : FileInput) (name : String) (passes : List String) :
    Result JsonOutput.Value := do
  let options ← passes.foldlM Optimizer.Options.disable {}
  let key ← input.resolve name
  let p := input.program
  let (graph,named) ← p.prepareRoots key
  let q ← graph.procedure key
  let units := products p graph key options
  let types := Typing.certify graph q.decl.name
  let src := input.evidence.reader p
  let claims := (renderedExport p graph q types units).toList.map ("renderedExport", ·) ++
    (renderedViews src.catalog src.input graph q types units named).toList.map ("renderedViews", ·) ++
    (renderedHost p graph q units).toList.map ("renderedHost", ·)
  if claims.isEmpty then throw s!"no public export reader for '{name}'"
  let row := JsonOutput.object [("procedure",.string key),("sourceName",.string q.decl.sourceName),
    ("location",.string q.decl.location),("proofs",JsonOutput.object claims)]
  return JsonOutput.object [("symbol",.string units.request.symbol),("without",JsonOutput.encode passes),
    ("exports",JsonOutput.encode [row])]

/-- Scopes shared by file and project queries. -/
inductive Query where
  | exports
  | entries
  | typing
  | procedure (name : String)
  | waits (name : String)
  | external (name : String) (without : List String)

def FileInput.query (input : FileInput) : Query → Result JsonOutput.Value
  | .exports => report input.program none (some input.root) input.evidence
  | .entries => inventory input.program input.owned input.evidence
  | .typing => pure (declaredTyping input.program)
  | .procedure name => do report input.program (some (← input.resolve name)) none input.evidence
  | .waits name => do waits input.program (← input.resolve name)
  | .external name passes => input.external name passes

end Vive.Compiler.Coverage
