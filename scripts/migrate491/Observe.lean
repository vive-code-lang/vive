-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.FileSignature
import Spawn

/-! Built against draft 491, outside the current compiler. Read the same captured
    source closure that resolved the old caller, including generated row origins. -/
open Lean Vive

namespace Migration

private def importInfo (dep : Source.FileImport × String) : Json :=
  let (d,path) := dep
  let kind := match d.kind with | .plain => "plain" | .publish => "publish" | .provider => "provider"
  Json.mkObj [("line",toJson d.line), ("name",toJson d.name), ("alias",toJson d.alias),
              ("kind",toJson kind), ("path",toJson path)]

private def origins (sites : Array Surface.Frame.RowOrigin) : Json :=
  .arr <| sites.map fun s => .arr #[toJson s.file, toJson s.number,
    toJson (s.changes.map fun e => [e.start,e.removed,e.inserted]),
    Json.mkObj ((s.fragment.map (·.keys.toList)).getD [] |>.map fun (k,v) => (k,toJson v.declared)),
    Json.mkObj (s.caller.toList.map fun (k,v) => (k,toJson v))]

private def slot (s : Core.Slot) : Json :=
  Json.mkObj [("name",toJson s.name), ("type",toJson s.ty.spelling), ("live",toJson s.live),
              ("roots",toJson s.roots)]

private def proc (p : Core.Proc) : Json :=
  let body := p.body.map fun ln =>
    Json.mkObj [("location",toJson ln.location), ("words",toJson ln.words),
                ("targets",toJson (Source.Targets.ofInstruction ln.content))]
  Json.mkObj [("name",toJson p.name), ("sourceName",toJson p.sourceName),
    ("location",toJson p.location), ("origin",toJson p.origin), ("private",toJson p.isPrivate),
    ("args",toJson (p.args.map slot)), ("locals",toJson (p.locals.map slot)),
    ("ok",toJson p.yes), ("err",toJson p.no), ("body",.arr body)]

open Surface.Driver in
private def signatures (files : Source.Files) (path : String) (frontend? : Option Surface.Frontend) :
    Except String Json := do
  let env ← files.authoringScope path
  let authored := AuthoredFrames.ofFiles files frontend? path env.calls
  let types := fileTypeNames files env.calls
  let physical := authored.entries.toArray.map fun (name,c) => frameSignatureInfo env.calls name c types
  let values := (frontend?.map fun p => scalarSignatureInfos {toFrontend := p}).getD #[]
  return .arr ((physical ++ values).map SignatureInfo.report)

private def tokens (path source : String) : Except String Json := do
  let rows := (source.splitOn "\n").toArray
  let literal := Source.AssemblyText.literalRows rows
  let mut asm := false
  let mut visible := #[]
  for (row,i) in rows.zipIdx do
    let r := row.toSubstring
    if Source.Rows.topLevel r then
      asm := Surface.Frame.FamilyDirective.assembly r || Source.RowHead.begins r ["private","asm"]
    let directive := Surface.Frame.FamilyDirective.control r.trimLeft ||
      Surface.Frame.FamilyDirective.invokes r
    let payload := literal.contains i || (asm && !Source.Rows.topLevel r) ||
      (r.trimLeft.front == '|' && !(r.trimLeft.toString.startsWith "||"))
    visible := visible.push (if payload && !directive then "" else row)
  let ts ← Surface.lexFrame path (String.intercalate "\n" visible.toList) 1
  return .arr <| ts.pop.map fun t => toJson [t.line,t.column,t.width]

def report (root : String) : IO Json := do
  let snapshot ← Source.Snapshot.capture [root] [] {} {frontends? := some {}}
  let files ← IO.ofExcept snapshot.toFiles.bindFrameImports
  let checked ← IO.ofExcept <| Compiler.fromFiles files
  let (path,source) := files.texts.head!
  let frontend? := snapshot.frontends?.bind (·[path]?)
  let views ← IO.ofExcept <| signatures files path frontend?
  let ts ← IO.ofExcept <| tokens path source
  let sites := files.preparedFrames.toList.filterMap fun (file,frame) =>
    frame.expansion.map fun e => (file,origins e.sites)
  let own := checked.procs.filter fun p => p.decl.origin == path || p.decl.location.startsWith (path ++ ":")
  return Json.mkObj [("sources",toJson (files.sourceTexts.map Prod.fst)),
    ("spawn",toJson (spawn checked)),
    ("imports",.arr ((files.importsAt path source).map importInfo)), ("origins",Json.mkObj sites),
    ("braced",toJson (Surface.Preamble.present source)), ("tokens",ts), ("signatures",views),
    ("procedures",toJson (own.map fun p => proc p.decl))]

end Migration

def main (args : List String) : IO Unit := do
  IO.println (← Migration.report args.head!).compress
