import Vive.Compiler.Opt.ProbeCaller
import Vive.Compiler.Opt.ProbeResult
import Vive.Compiler.Opt.Request
import Vive.Core.Native

namespace Vive.Compiler.Opt
open Core Lean

def cExport (p : Checked) (r : Request) : Result C.Export := do
  let emit ← prepareExports p r.trusted (policy := r.policy) (options := r.options)
  emit r.root "vive_probe" .external

private def checkedProcess (cmd : String) (args : Array String) : IO String := do
  let p ← IO.Process.output {cmd,args}
  unless p.exitCode == 0 do throw (IO.userError s!"{cmd} exited {p.exitCode}: {p.stderr}")
  return p.stdout

/-- Exercise the public host ABI, including the refusal output sentinel. -/
def probe (p : Checked) (r : Request) : IO (Json × Option ProbeFailure) := do
  let abi ← IO.ofExcept (HostCall.prepare p r.root r.inputs)
  let start ← IO.monoNanosNow
  let reference ← IO.ofExcept (abi.observeReference p r.root)
  let refTime ← IO.monoNanosNow
  let unit ← IO.ofExcept (cExport p r)
  let code := unit.code
  let exportTime ← IO.monoNanosNow
  if let some path := r.saveC then IO.FS.writeFile path code
  let cc := (← IO.getEnv "CC").getD "clang"
  let runtime := r.runtime.getD ((← IO.appPath).parent.getD "." / "../../../runtime").toString
  IO.FS.withTempDir fun dir => do
    let c := dir / "worker.c"
    let caller := dir / "caller.c"
    let exe := dir / "probe"
    IO.FS.writeFile c code
    IO.FS.writeFile caller abi.caller
    let sources := #[c.toString,caller.toString]
    let sources := if unit.runtime then sources.push (System.FilePath.mk runtime / "runtime.c").toString else sources
    let beginCC ← IO.monoNanosNow
    discard <| checkedProcess cc (#["-std=c11","-O3","-I",runtime] ++ sources ++ #["-o",exe.toString,"-lm","-pthread"])
    let beginRun ← IO.monoNanosNow
    let execution ← IO.Process.output {cmd := exe.toString}
    let endRun ← IO.monoNanosNow
    let (native,callNs,nativeDifference) ← if execution.exitCode == 0 then do
      let (value,ns) ← IO.ofExcept (abi.native execution.stdout)
      pure (toJson value,toJson ns,abi.firstDifference reference value)
    else do
      let code := toJson execution.exitCode.toNat
      let value := Json.mkObj [("status",toJson "native-exit"),("exit",code),("diagnostic",toJson execution.stderr)]
      pure (value,Json.null,some ⟨[toJson "exit"],"native-exit",toJson 0,code⟩)
    let refDifference := r.expected.bind fun j => abi.expectedDifference j reference
    let failure := refDifference.map (ProbeFailure.mk "reference") <|> nativeDifference.map (ProbeFailure.mk "native")
    let report := Json.mkObj [("reference",toJson reference),("native",native),("match",toJson nativeDifference.isNone),
      ("firstMismatch",toJson (failure.map (·.stage))),("firstDifference",toJson (failure.map (·.difference))),
      ("referenceNs",toJson (refTime-start)),("coreExportNs",toJson (exportTime-refTime)),
      ("cCompileAndLinkNs",toJson (beginRun-beginCC)),("nativeCallNs",callNs),("nativeProcessNs",toJson (endRun-beginRun))]
    let report := if let some j := r.expected then report.setObjVal! "expected" j else report
    return (report,failure)
end Vive.Compiler.Opt
