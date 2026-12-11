-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Wire
import Vive.Surface.Export
import Vive.Compiler.Check
import Vive.Source.Module
import Vive.Compiler.Native
import Vive.Compiler.Service

namespace Vive.Surface.Driver
open Lean _root_.System

private def mappingJson (row : Export.Mapping) : Json :=
  let fields := [("core_line",toJson row.coreLine),("line",toJson row.site.line),("column",toJson row.site.column)]
  json (row.file.elim fields (fun f => ("source",toJson f) :: fields))

def documentJson (entry : String) (d : Export.Document) (selection : Option Json := none) : Json := json <|
  [("core",toJson d.text),("core_entry",toJson entry)] ++
  (if d.mapped then [("mappings",.arr (d.mappings.map mappingJson))] else []) ++
  selection.toList.map (fun x => ("call_selection",x))

def productJson (prod : Export.Product) (mapped := true) : Json :=
  documentJson prod.entry (prod.write {mapped}) prod.selection

def executionJson (r : Json) (product : Export.Product) (observation : Json) : Json :=
  if (r.getObjValAs? Bool "observationOnly").toOption.getD false then
    json [("observation",observation)]
  else (productJson product).setObjVal! "observation" observation

/-- Generated calls use a virtual root. Its imports resolve from the working
    directory, while disk dependencies retain their canonical identities. -/
def checkProduct (p : Export.Product) (buffers : Std.HashMap String String) : IO Core.Checked := do
  let path : FilePath := "<generated>"
  let selector := fun (d : Source.Declaration) => d.words.head? == some "providers"
  let (groups,declarations) := if p.declarations.any selector then p.declarations.partition selector else (#[],p.declarations)
  let providers ← ModuleGraph.providerPaths (groups.toList.flatMap fun d => d.words.tail.map FilePath.mk) buffers
  let root : Source.Module := {file := some path.toString,declarations}
  unless !providers.isEmpty || root.declarations.any (·.words.head? == some "import") do
    return ← IO.ofExcept (Compiler.check [root])
  -- Headers belong to the generated unit for import visibility. Keep the
  -- authored body locations and the already tokenized import paths.
  let declarations := root.declarations.map fun d => {d with header := {d.header with file := root.file}}
  let unit : Frame.Pending := {unit := {root with declarations}}
  let frames := Std.HashMap.ofList [(path.toString,unit)]
  let overlay := buffers.insert path.toString ""
  let snapshot ← Source.Snapshot.visit path {frames} overlay {} {providers}
  let files := {snapshot.toFiles with texts := snapshot.texts.reverse}
  IO.ofExcept do Compiler.fromFiles (← files.bindFrameImports)

def checkExecutableProduct (p : Export.Product) (buffers : Std.HashMap String String) : IO Core.Checked := do
  let graph ← checkProduct p buffers
  IO.ofExcept <| Compiler.checkExecutable graph
  return graph

def runCore (graph : Core.Checked) (types : TypeEnv) (result : Ty) : Except String Json := do
  Compiler.Service.runWith (← graph.reachable "main") {} fun _ ok x _ =>
    let words := x.1.1.filterMap fun row =>
      if let .word w := row.val then some w.toNat else none
    observeScalar types result ok words

private def command (cmd : String) (args : Array String) : IO String := do
  let output ← IO.Process.output {cmd,args}
  if output.exitCode != 0 then
    throw <| IO.userError s!"tool failed ({output.exitCode}): {cmd}\n{output.stderr.trimRight}"
  return output.stdout

def debugInfo? (r : Json) : Option Core.DebugInfo :=
  let stepping := field? r "debug" == some (.bool true)
  if stepping || field? r "debugInfo" == some (.bool true) then some {stepping} else none

def buildCore (graph : Core.Checked) (r : Json) (profile := "scalar-0") : IO Json := do
  let target : FilePath := ← stringField r "output"
  let debug := debugInfo? r
  let opt := if debug.any (·.stepping) then "0" else (string? r "opt").getD "2"
  let options : Core.Optimizer.Options := {}
  let options := debug.elim options options.withDebug
  let unit ← IO.ofExcept <| Compiler.executable graph true (options := options)
  let runtime := (← IO.appDir) / "../../../runtime"
  let flags : Array String := if opt != "s" then #[] else if Platform.isOSX then #["-Wl,-dead_strip"]
    else #["-ffunction-sections","-fdata-sections","-Wl,--gc-sections"]
  let cc := (← IO.getEnv "CC").getD "cc"
  let parent := (← IO.currentDir) / target.parent.getD "."
  let flags := if debug.isSome then flags ++ #["-g","-fno-omit-frame-pointer","-fno-optimize-sibling-calls"] else flags
  -- Clang names the dSYM after the executable. Keep it beside the published image.
  let dsym := debug.isSome && Platform.isOSX
  let flags := if dsym then flags ++ #["-dsym-dir",parent.toString] else flags
  let stage : FilePath := (← command "mktemp" #["-d",(parent / ".vive-build-XXXXXXXX").toString]).trim
  try
    let name := if dsym then target.fileName.getD "program" else "program"
    let c := stage / (name ++ ".c")
    let binary := stage / name
    let math := if Platform.isOSX then "-lm" else "-Wl,--push-state,--as-needed,-lm,--pop-state"
    IO.FS.writeFile c unit.render
    discard <| command cc (#["-std=c11","-O" ++ opt] ++ flags ++ #["-DVIVE_OBSERVE=1","-pthread","-I",runtime.toString,
      c.toString,(runtime / "runtime.c").toString,math,"-o",binary.toString])
    IO.Prim.setAccessRights binary 0o755
    let size := (← binary.metadata).byteSize
    IO.FS.rename binary target
    return json [("status","built"),("profile",toJson profile),("format","Core observation JSON executable"),("bytes",toJson size.toNat)]
  finally
    IO.FS.removeDirAll stage

end Vive.Surface.Driver
