import Vive.Compiler.Opt.ProbeABI
import Vive.Compiler.Reference

namespace Vive.Compiler.Opt
open Core Lean

private def checkedProcess (cmd : String) (args : Array String) : IO String := do
  let p ← IO.Process.output {cmd,args}
  unless p.exitCode == 0 do throw (IO.userError s!"{cmd} exited {p.exitCode}: {p.stderr}")
  return p.stdout

/-- Exercise the public host ABI, including the refusal output sentinel. -/
def probe (p : Checked) (r : Request) : IO Json := do
  let abi ← IO.ofExcept (ProbeABI.prepare p r)
  let start ← IO.monoNanosNow
  let reference ← IO.ofExcept (abi.reference p r.root)
  let refTime ← IO.monoNanosNow
  let unit ← IO.ofExcept (cSource p r)
  let exportTime ← IO.monoNanosNow
  if let some path := r.saveC then IO.FS.writeFile path unit
  let cc := (← IO.getEnv "CC").getD "clang"
  let runtime := r.runtime.getD ((← IO.appPath).parent.getD "." / "../../../runtime").toString
  IO.FS.withTempDir fun dir => do
    let c := dir / "worker.c"
    let caller := dir / "caller.c"
    let exe := dir / "probe"
    IO.FS.writeFile c unit
    IO.FS.writeFile caller abi.caller
    let beginCC ← IO.monoNanosNow
    discard <| checkedProcess cc #["-std=c11","-O3","-I",runtime,c.toString,caller.toString,"-o",exe.toString,"-lm","-pthread"]
    let beginRun ← IO.monoNanosNow
    let execution ← IO.Process.output {cmd := exe.toString}
    let endRun ← IO.monoNanosNow
    let (native,callNs) ← if execution.exitCode == 0 then do
      let (value,ns) ← IO.ofExcept (abi.native execution.stdout)
      pure (value,toJson ns)
    else pure (Json.mkObj [("status",toJson "native-exit"),("exit",toJson execution.exitCode.toNat),
      ("diagnostic",toJson execution.stderr)],Json.null)
    return Json.mkObj [("reference",reference),("native",native),("match",toJson (native == reference)),
      ("referenceNs",toJson (refTime-start)),("coreExportNs",toJson (exportTime-refTime)),
      ("cCompileAndLinkNs",toJson (beginRun-beginCC)),("nativeCallNs",callNs),("nativeProcessNs",toJson (endRun-beginRun))]
end Vive.Compiler.Opt
