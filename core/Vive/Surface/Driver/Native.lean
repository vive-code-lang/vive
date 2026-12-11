-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Wire
import Vive.Surface.Export
import Vive.Compiler.Native
import Vive.Compiler.Reference

namespace Vive.Surface.Driver
open Lean _root_.System

/-- Admit generated declarations directly. Resolve external imports through
    the ordinary file loader with the generated root supplied in memory. -/
def checkProduct (dir : FilePath) (p : Export.Product) : IO Core.Checked := do
  let path := (← IO.FS.realPath dir) / "program.vive"
  let root : Source.Module := {file := some path.toString, declarations := p.declarations}
  unless root.declarations.any (·.words.head? == some "import") do
    return ← IO.ofExcept (Compiler.check [root])
  -- Headers belong to the generated unit for import visibility. Keep the
  -- authored body locations and pass each import path as one token.
  let root := {root with declarations := root.declarations.map fun d =>
    {d with header := {d.header with file := root.file}}}
  let frames := Std.HashMap.ofList [(path.toString,({unit := root} : Frame.Pending))]
  let files ← Source.loadRoots [path] [(path.toString,p.text)] (frames := frames)
  IO.ofExcept (Compiler.fromFiles files)

private def checkedProgram (dir : FilePath) (p : Export.Product) : IO Core.Checked := do
  let graph ← checkProduct dir p
  IO.ofExcept <| Compiler.checkExecutable graph
  return graph

def runCoreIn (dir : FilePath) (p : Export.Product) (types : TypeEnv) (result : Ty) : IO Json := do
    let graph ← checkedProgram dir p
    let observation ← IO.ofExcept <| Compiler.reference graph ["--observe"]
    IO.ofExcept <| observed types result (← IO.ofExcept <| Json.parse observation)

private def command (cmd : String) (args : Array String) : IO String := do
  let output ← IO.Process.output {cmd,args}
  if output.exitCode != 0 then
    throw <| IO.userError s!"tool failed ({output.exitCode}): {cmd}\n{output.stderr.trimRight}"
  return output.stdout

def buildCoreIn (dir : FilePath) (p : Export.Product) (target : FilePath) (opt : String) : IO Json := do
    let graph ← checkedProgram dir p
    let unit ← IO.ofExcept <| Compiler.executable graph true
    let c := dir / "program.c"
    IO.FS.writeFile c unit.render
    let runtime := (← IO.appDir) / "../../../runtime"
    let flags : Array String := if opt != "s" then #[] else if Platform.isOSX then #["-Wl,-dead_strip"]
      else #["-ffunction-sections","-fdata-sections","-Wl,--gc-sections"]
    let cc := (← IO.getEnv "CC").getD "cc"
    let temporary : FilePath := (← command "mktemp" #[(target.parent.getD "." / ".vive-program-XXXXXXXX").toString]).trim
    try
      discard <| command cc (#["-std=c11","-O" ++ opt] ++ flags ++ #["-DVIVE_OBSERVE=1","-pthread","-I",runtime.toString,
        c.toString,(runtime / "runtime.c").toString,"-o",temporary.toString])
      IO.Prim.setAccessRights temporary 0o755
      let size := (← temporary.metadata).byteSize
      IO.FS.rename temporary target
      return json [("status","built"),("profile","scalar-0"),("format","Core observation JSON executable"),("bytes",toJson size.toNat)]
    finally
      if ← temporary.pathExists then IO.FS.removeFile temporary

end Vive.Surface.Driver
