-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage
import Vive.Compiler.Coverage.Command

namespace Vive.Compiler.Coverage
open Core

private def FileInput.resolve (input : FileInput) (name : String) : Result String := do
  let ⟨p,root,evidence⟩ := input
  let owned := ownedByFile root
  if evidence matches .standalone _ then
    let q ← p.procedure name
    unless owned q || publicEntry evidence (some root) q do
      throw s!"procedure '{name}' is outside the public interface of '{root}'"
  if evidence matches .client _ then
    let candidates := p.procs.filter fun q => owned q && (q.decl.name == name || q.decl.sourceName == name)
    let [entry] := candidates | throw s!"unknown or ambiguous Surface entry '{name}'"
    return entry.decl.name
  return name

def FileInput.query (input : FileInput) (args : List String) : Result JsonOutput.Value := do
  let ⟨p,root,evidence⟩ := input
  if args == ["--typing"] then return declaredTyping p
  let owned := ownedByFile root
  if args == ["--entries"] then return ← inventory p owned evidence
  let some name := args.head? | report p none (some root) evidence
  let key ← input.resolve name
  if args == [name,"--waits"] then return ← waits p key
  report p (some key) (some root) evidence

/-- Compare only the public C export produced with these pass settings. -/
private def FileInput.external (input : FileInput) (name : String) (passes : List String)
    (options : Optimizer.Options) : Result JsonOutput.Value := do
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

private structure Options where
  without : Array String := #[]
  query : List String := []
  library : Option System.FilePath := none
  metadata : Option System.FilePath := none

private def parse (opts : Options) : List String → Option Options
  | [] =>
    if opts.query.length ≤ 1 || opts.query matches [_, "--waits"] then some opts else none
  | "--core-library" :: file :: rest =>
    if opts.library.isSome then none else parse {opts with library := some file} rest
  | "--host-types" :: file :: rest =>
    if opts.metadata.isSome then none else parse {opts with metadata := some file} rest
  | "--without" :: pass :: rest => parse {opts with without := opts.without.push pass} rest
  | ["--core-library"] | ["--host-types"] | ["--without"] => none
  | key :: rest => parse {opts with query := opts.query ++ [key]} rest

def file (path : System.FilePath) (args : List String) : IO UInt32 := do
  let some opts := parse {} args | IO.eprintln usage; return 2
  let grants ← opts.metadata.mapM IO.FS.readFile
  let input ← loadFile path opts.library grants
  if !opts.without.isEmpty then
    let [name] := opts.query | IO.eprintln usage; return 2
    if name.startsWith "--" then IO.eprintln usage; return 2
    let passes := opts.without.toList
    let options ← readExportOptions (passes.flatMap fun p => ["--without",p])
    IO.println (← IO.ofExcept (input.external name passes options.optimizer)).compress
  else IO.println (← IO.ofExcept (input.query opts.query)).compress
  return 0

end Vive.Compiler.Coverage
