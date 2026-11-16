-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Wire
import Vive.Compiler.Native
import Vive.Compiler.Reference

namespace Vive.Surface.Driver
open Lean _root_.System

def runCore (text : String) (types : TypeEnv) (result : Ty) : IO Json :=
  IO.FS.withTempDir fun dir => do
    let source := dir / "program.vive"
    IO.FS.writeFile source text
    let graph ← Compiler.load source
    IO.ofExcept <| Compiler.checkExecutable graph
    let observation ← IO.ofExcept <| Compiler.reference graph ["--observe"]
    IO.ofExcept <| observed types result (← IO.ofExcept <| Json.parse observation)

private def command (cmd : String) (args : Array String) : IO String := do
  let output ← IO.Process.output {cmd,args}
  if output.exitCode != 0 then
    throw <| IO.userError s!"tool failed ({output.exitCode}): {cmd}\n{output.stderr.trimRight}"
  return output.stdout

def buildCoreIn (dir : FilePath) (text : String) (target : FilePath) (opt : String) : IO Json := do
    let core := dir / "program.vive"
    IO.FS.writeFile core text
    let graph ← Compiler.load core
    IO.ofExcept <| Compiler.checkExecutable graph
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

def buildCore (text : String) (target : FilePath) (opt : String) : IO Json :=
  IO.FS.withTempDir fun dir => buildCoreIn dir text target opt

end Vive.Surface.Driver
