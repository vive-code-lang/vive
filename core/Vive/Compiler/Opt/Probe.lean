import Vive.Compiler.HostCall.Typed
import Vive.Compiler.Opt.ProbeCaller
import Vive.Compiler.Opt.ProbeResult
import Vive.Compiler.Opt.Request
import Vive.Compiler.Opt.Selection
import Vive.Core.Native

namespace Vive.Compiler.Opt
open Core Lean

def Root.cExport (entry : Root) (r : Request) (finish : Native.Lowering → C.Export → α)
    (byValue := false) : Result α := do
  let (graph,_) ← entry.concrete.get
  renderSpecialized graph entry.name "vive_probe" r.trusted .external finish
    (policy := r.policy) (options := r.options) (byValue := byValue)

private def checkedProcess (cmd : String) (args : Array String) : IO String := do
  let p ← IO.Process.output {cmd,args}
  unless p.exitCode == 0 do throw (IO.userError s!"{cmd} exited {p.exitCode}: {p.stderr}")
  return p.stdout

private structure ReferenceProbe where
  abi : HostCall
  observed : HostCall.Observation
  windows : HostCall.Windows
  objects : Std.HashMap Ty ObjectShape
  failure : Option ProbeFailure
  ns : Nat

private def observe (entry : Root) (r : Request) : ExceptT String IO ReferenceProbe := do
  let abi ← liftExcept (HostCall.prepare entry.program entry.name r.inputs entry.typeLabel)
  let mut objects : Std.HashMap Ty ObjectShape := {}
  for (s,_) in abi.results.fields ++ abi.edits do
    unless s.ty.hostResultRep?.isSome || s.ty.isWindow || objects.contains s.ty do
      let shape ← liftExcept (HostCall.objectShape entry.program.records s.ty false)
      objects := objects.insert s.ty shape
  let start ← IO.monoNanosNow
  let host ← liftExcept (prepareHostEntry entry.program entry.name true)
  let (stop,mem) ← liftExcept (abi.invoke host 100000 {})
  let observed ← liftExcept (abi.observe host stop mem)
  let elapsed := (← IO.monoNanosNow) - start
  -- Resolve each returned region to the input array declared in the C caller.
  let mut windows : HostCall.Windows := {}
  if let .returned ok slots := stop then
    let live := host.proc.decl.args.zipIdx.filter (·.1.live)
    let inputs := (live.filter (·.1.ty.isWindow)).toArray
    for (s,i) in (if ok then abi.results.yes else abi.results.no) do
      if let some (.byteView ⟨region,first,n⟩) := slots[i]! then
        let input? : Option Nat := match region with
          | .stored id => inputs[id - host.program.byteData.size]?.map (·.2)
          | .immutable bytes => do
            -- A complete snapshot of the sole octet lender starts at its base.
            let [name] := s.roots | none
            let ((parent,k),arg) ← (live.zip abi.arguments).find? (·.1.1.name == name)
            let count ← match parent.ty, arg.value with
              | .slice .octet, .object _ (.slice _ lo hi) => some (hi-lo)
              | .ref (.array size .octet), _ => some size
              | _, _ => none
            guard (count == bytes.size)
            return k
        let some input := input? | throw <|
          "use an external oracle for the address of the window from " ++ " or ".intercalate (s.roots.map abi.label)
        -- Empty resident slices enter C with a null base.
        if let .immutable bytes := region then
          if bytes.isEmpty then continue
        let stride ← liftExcept (HostCall.windowStride host.program.records s.ty)
        windows := windows.insert i ⟨input,first,n,n*stride⟩
  let difference := r.expected.bind fun j => abi.expectedDifference j observed
  return ⟨abi, observed, windows, objects, difference.map (ProbeFailure.mk "reference"), elapsed⟩

structure ProbeRun where
  report : Json
  failure : Option ProbeFailure
  worker : Option Optimizer.Procedure

private def ReferenceProbe.run (ref : ReferenceProbe) (entry : Root) (r : Request)
    (guards := false) : IO ProbeRun := do
  let abi := ref.abi
  let start ← IO.monoNanosNow
  let name ← if guards && r.worker.isSome then
    (·.worker) <$> IO.ofExcept (entry.select r.worker)
    else pure entry.name
  let (unit,worker,layout) ← IO.ofExcept <| entry.cExport r (byValue := !abi.results.no.isEmpty) fun lowering unit =>
    (unit,if guards then lowering.worker? name else none,lowering.layout)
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
    IO.FS.writeFile caller (abi.caller (← IO.ofExcept <| entry.program.entry entry.name).decl
      ref.windows ref.objects layout unit.publicHeader)
    let sources := #[c.toString,caller.toString]
    let sources := if unit.runtime then sources.push (System.FilePath.mk runtime / "runtime.c").toString else sources
    let beginCC ← IO.monoNanosNow
    discard <| checkedProcess cc (#["-std=c11","-O3","-I",runtime] ++ sources ++ #["-o",exe.toString,"-lm","-pthread"])
    let beginRun ← IO.monoNanosNow
    let execution ← IO.Process.output {cmd := exe.toString}
    let endRun ← IO.monoNanosNow
    let (native,callNs,nativeDifference) ← if execution.exitCode == 0 then do
      let (value,ns,diff) ← IO.ofExcept (abi.native entry.program.records ref.objects ref.observed execution.stdout)
      pure (value,toJson ns,diff)
    else do
      let code := toJson execution.exitCode.toNat
      let value := Json.mkObj [("status",toJson "native-exit"),("exit",code),("diagnostic",toJson execution.stderr)]
      pure (value,Json.null,some ⟨[toJson "exit"],"native-exit",toJson 0,code⟩)
    let failure := ref.failure <|> nativeDifference.map (ProbeFailure.mk "native")
    let report := Json.mkObj [("reference",toJson ref.observed),("native",native),("match",toJson nativeDifference.isNone),
      ("firstMismatch",toJson (failure.map (·.stage))),("firstDifference",toJson (failure.map (·.difference))),
      ("referenceNs",toJson ref.ns),("coreExportNs",toJson (exportTime-start)),
      ("cCompileAndLinkNs",toJson (beginRun-beginCC)),("nativeCallNs",callNs),("nativeProcessNs",toJson (endRun-beginRun))]
    let report := if let some j := r.expected then report.setObjVal! "expected" j else report
    return ⟨report,failure,worker⟩

/-- Exercise the public host ABI, including the refusal output sentinel. -/
def Root.probe (entry : Root) (r : Request) : IO ProbeRun := do
  let ref ← IO.ofExcept (← (observe entry r).run)
  ref.run entry r (r.stage == "guards")

private def ProbeFailure.sameSymptom (a b : ProbeFailure) : Bool :=
  let x := a.difference
  let y := b.difference
  a.stage == b.stage && x.path == y.path && x.kind == y.kind &&
    (x.kind != "native-exit" || x.actual == y.actual) &&
    (x.kind != "status" || x.expected == y.expected)

/-- A reference discrepancy is always first. If it rules out the saved
    symptom, the candidate needs no native build. -/
def Root.reproduce? (entry : Root) (r : Request) (previous : Option ProbeFailure) : IO (Option ProbeFailure) := do
  let .ok ref ← (observe entry r).run | return none
  if let some want := previous then
    unless ref.failure.elim (want.stage == "native") want.sameSymptom do return none
  let failure := (← ref.run entry r).failure
  return failure.filter fun actual => previous.all (·.sameSymptom actual)

end Vive.Compiler.Opt
