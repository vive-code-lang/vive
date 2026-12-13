-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.FileSignature
import Vive.Surface.Driver.Interface

open Lean Vive

namespace Migration

/-- Keep the authored slots and statements even when a family supplies
    the procedure name, a type or an operand. -/
private def authoredBlocks (path source : String) : Except String Json := do
  let rows := Source.Rows.foldVisible source (fun rs r => rs.push r) #[]
  let mut result := #[]
  let mut previous : Source.Line := default
  let mut stop := 0
  for row in rows do
    if row.number <= stop then continue
    let words := Source.lineTokens row.slice
    if words.isEmpty then continue
    let physical := words == ["surface","frame","{"]
    if physical || words == ["surface","{"] || words.take 2 == ["surface","->"] then
      let decl : Source.Declaration := {header := previous}
      let p ← decl.parseProcedure
      let flags := (decl.words.drop 2).takeWhile (· != "in")
      let some (last,body) ← Source.Braced.ending row path physical
        | throw s!"{path}:{row.number}: locate the complete embedded block"
      stop := last.number
      let entry := p.frame.entry.map fun
        | .slot f => " ".intercalate (f.mode.words f.render)
        | field => field.entryToken
      let labels := fun (e : Source.Exit) => if e.inheritEntry then "=" :: e.fields else e.fields
      let fs := p.frame.formals
      let dest := if words[1]? == some "->" then words[2]? else (fs.find? (!·.live)).map (·.name)
      let value := !physical && Surface.Frame.isValueFrame p.frame fs && fs.dropLast.all (·.byValue)
      let statements ← if physical then pure Json.null else do
        let (stmts,_) ← Surface.parseBody path body row.number
        pure (Surface.SyntaxJson.statements {} stmts)
      result := result.push (Json.mkObj [
        ("name",toJson p.name),("header",toJson previous.number),("marker",toJson row.number),("end",toJson stop),
        ("entry",toJson entry),("ok",toJson (labels p.frame.ok)),("err",toJson (labels p.frame.err)),
        ("flags",toJson flags),("destination",toJson dest),("value",toJson value),("statements",statements)])
    previous := {number := row.number,content := words}
  return .arr result

def embedded (files : Source.Files) (path source : String) : Except String Json := do
  unless !Surface.Preamble.present source && Source.hasEmbedded source do return .null
  let env ← files.authoringScope path
  let expanded := (files.preparedFrames[path]?.bind (·.expansion)).elim source (·.source)
  let (unit,blocks) ← Source.embeddedBodies expanded path env
  let bodies ← Surface.mapFramedValues path unit.declarations blocks.values env.calls
    fun _ types fn _ _ => pure (types,fn)
  let types := (bodies[0]?.map Prod.fst).getD default
  let parsed : Surface.ParsedModule := default
  let view : Surface.Driver.Interface := {
    root := parsed,moduleName := "",publicNames := {},publicTypes := {},
    checked := {types,functions := bodies.map (·.2)}}
  let checked ← view.inspect true
  return Json.mkObj [("tree",Surface.SyntaxJson.tree parsed),("checked",checked),
    ("blocks",← authoredBlocks path source)]

end Migration
