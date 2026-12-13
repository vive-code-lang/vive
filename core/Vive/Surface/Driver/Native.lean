-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Wire
import Vive.Surface.Export
import Vive.Compiler.Check
import Vive.Compiler.Native

namespace Vive.Surface.Driver
open Lean _root_.System

private def mappingJson (row : Export.Mapping) : Json :=
  let fields := [("core_line",toJson row.coreLine),("line",toJson row.site.line),("column",toJson row.site.column)]
  json (row.file.elim fields (fun f => ("source",toJson f) :: fields))

def productJson (prod : Export.Product) (mapped := true) : Json :=
  let doc := ({mapped} : Export.Document).declarations prod.declarations
  json <| [("core",toJson doc.text),("core_entry",toJson prod.entry)] ++
    if mapped then [("mappings",.arr (doc.mappings.map mappingJson))] else []

def executionJson (r : Json) (product : Export.Product) (observation : Json) : Json :=
  if (r.getObjValAs? Bool "observationOnly").toOption.getD false then
    json [("observation",observation)]
  else (productJson product).setObjVal! "observation" observation

private def command (cmd : String) (args : Array String) : IO String := do
  let output ← IO.Process.output {cmd,args}
  if output.exitCode != 0 then
    throw <| IO.userError s!"tool failed ({output.exitCode}): {cmd}\n{output.stderr.trimRight}"
  return output.stdout

def debugInfo? (r : Json) : Option Core.DebugInfo :=
  let stepping := field? r "debug" == some (.bool true)
  if stepping || field? r "debugInfo" == some (.bool true) then some {stepping} else none

def buildCore (graph : Core.Checked) (r : Json) (profile := "scalar-0") (root := "main") : IO Json := do
  let target : FilePath := ← stringField r "output"
  let debug := debugInfo? r
  let opt := if debug.any (·.stepping) then "0" else (string? r "opt").getD "2"
  let options : Core.Optimizer.Options := {}
  let options := debug.elim options options.withDebug
  let unit ← IO.ofExcept <| Compiler.executable graph true (options := options) (root := root)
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
