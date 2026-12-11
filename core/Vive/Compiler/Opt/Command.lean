import Vive.Compiler.CommandSource
import Vive.Compiler.LoopReport
import Vive.Compiler.Options
import Vive.Compiler.Reference
import Vive.Compiler.Opt.Inspect
import Vive.Compiler.Opt.Reduce
import Vive.Compiler.Opt.Probe

namespace Vive.Compiler.Opt
open Core Lean

def usage := "vive opt (inspect|compare|repro|replay|refresh|edit|reduce|probe) FILE [ROOT] [--proc NAME] [--at PC|SOURCE] [--through STAGE] [--without PASS] [--emit ssa|bounds|c|reference] [--out FILE] [--keep proved|kept|mismatch] [--expect JSON] [--save-case FILE.vir] [--oracle EXECUTABLE] [--json] [-- INPUTS...]"

private def render (p : Checked) (r : Request) : Result String := do
  if r.emit == "c" || r.stage == "c" then return ← cSource p r
  if r.emit == "reference" then
    if let .ok abi := HostCall.prepare p r.root r.inputs then return (← abi.reference p r.root).compress
    return ← Compiler.reference p (r.root :: r.inputs)
  let r := if r.emit == "bounds" then {r with stage := "bounds"} else r
  display (← report p r) r

private def observation (p : Checked) (r : Request) : IO String := do
  if r.stage != "loops" || r.emit == "c" || r.emit == "reference" then return ← IO.ofExcept (render p r)
  let lines ← IO.mkRef #[]
  let request : LoopReport.Request := {root := r.root, instanceName := r.worker, json := r.json, trusted := r.trusted}
  let status ← LoopReport.runChecked p request r.policy r.options (fun line => lines.modify (·.push line))
  unless status == 0 do throw (IO.userError "loop inspection failed")
  return String.intercalate "\n" (← lines.get).toList

private def diff (a b : String) := IO.FS.withTempFile fun left l =>
  IO.FS.withTempFile fun right r => do
    left.putStrLn a; left.flush
    right.putStrLn b; right.flush
    let result ← IO.Process.output {cmd := "diff", args := #["-u","-L","normal","-L","experiment",l.toString,r.toString]}
    if result.exitCode > 1 then throw (IO.userError result.stderr)
    return result.stdout

private def ProbeFailure.sameSymptom (a b : ProbeFailure) : Bool :=
  let x := a.difference
  let y := b.difference
  a.stage == b.stage && x.path == y.path && x.kind == y.kind &&
    (x.kind != "native-exit" || x.actual == y.actual) &&
    (x.kind != "status" || x.expected == y.expected)

private def accept (r : Request) (expected : Option (String × String)) (s : Snapshot) : IO (Option Snapshot) := do
  let .ok p := s.admit | return none
  if let some oracle := r.oracle then
    return ← IO.FS.withTempDir fun dir => do
      let path := dir / "candidate.vir"
      writeSnapshot s path
      let result ← IO.Process.output {cmd := oracle, args := #[path.toString,r.root] ++ r.inputs.toArray}
      if result.exitCode > 1 then throw (IO.userError s!"oracle failed ({result.exitCode}): {result.stderr}")
      return if result.exitCode == 0 then some s else none
  if r.predicate == "mismatch" then
    unless (HostCall.prepare p r.root r.inputs >>= fun abi => abi.reference p r.root).isOk do return none
    let (_, some failure) ← probe p r | return none
    if let some previous := s.probe?.bind (·.failure) then
      unless previous.sameSymptom failure do return none
    return some (s.withProbe r.toProbeInput (some failure))
  let .ok j := report p {r with stage := "bounds"} | return none
  let .ok rows := j.getObjValAs? (List Json) "accesses" | return none
  let keep := rows.any fun row => (row.getObjValAs? Bool "proved").toOption == some (r.predicate == "proved") &&
    expected.all fun (producer,required) =>
      (row.getObjValAs? String "producer").toOption == some producer &&
      (row.getObjValAs? String "required").toOption == some required
  return if keep then some s else none

private def readRequest (root : String) (saved : Option Snapshot) (flags : List String) : IO Request := do
  let input := ((saved.bind (·.probe?)).map (·.toProbeInput)).getD {}
  let (policy,loopProfile) ← Compiler.loadLoopProfile input.loopProfile
  let options ← IO.ofExcept (input.disabled.foldlM Optimizer.Options.disable {})
  IO.ofExcept (parse {toProbeInput := {input with loopProfile},root,options,policy} flags)

def run (args : List String) : IO UInt32 := do
  if args.isEmpty || args == ["--help"] || args == ["help"] then
    IO.println usage
    IO.println ("stages: " ++ String.intercalate ", " stages)
    IO.println "See core/tools/optimizer.md for replay, editing, pass experiments and native probes."
    return 0
  try
    let mode :: path :: rest := args | throw (IO.userError usage)
    let bundle := path.endsWith ".vir" || ["replay","refresh"].contains mode
    let saved ← if bundle then some <$> readSnapshot path else pure none
    let (root,flags) ← match rest,saved with
      | name :: flags, _ =>
        if name.startsWith "--" then do
          let some s := saved | throw (IO.userError usage)
          pure (s.root,rest)
        else pure (name,flags)
      | [],some s => pure (s.root,[])
      | [],none => throw (IO.userError usage)
    if let some s := saved then
      unless s.root == root do throw (IO.userError s!"snapshot root is {s.root}; use --proc to select a worker")
    let r ← readRequest root saved flags
    let native ← Compiler.exportOptions ["vive_probe"] r.nativeFlags
    if saved.isSome && !native.modules.isEmpty then throw (IO.userError "module choices belong to capture")
    let r := {r with trusted := native.trusted}
    let r ← if let some s := saved then IO.ofExcept (s.resolveWorker r) else pure r
    let start ← IO.monoNanosNow
    let input ← if let some s := saved then pure (ProgramInput.snapshot s)
      else pure <| ProgramInput.files (← CommandSource.capture path native.modules).files
    if ["repro","refresh","edit","reduce"].contains mode then
      let some out := r.output | throw (IO.userError "supply --out FILE.vir")
      let s ← IO.ofExcept (input.capture r)
      let s ← if mode == "refresh" then IO.ofExcept s.refresh else if mode == "edit" then do
        let some replacement := r.replacement | throw (IO.userError "supply --replace INSTRUCTION")
        IO.ofExcept (s.edit r replacement)
      else if mode == "reduce" then do
        unless r.site.isSome || r.oracle.isSome || r.predicate == "mismatch" do throw (IO.userError "select a bounds symptom with --at or supply --oracle")
        let (r,expected) ← if r.oracle.isSome || r.predicate == "mismatch" then pure (r,none) else do
          let result ← IO.ofExcept (report (← IO.ofExcept s.admit) {r with stage := "bounds"})
          let [site] ← IO.ofExcept (result.getObjValAs? (List Json) "accesses")
            | throw (IO.userError "select one access for reduction")
          let location ← IO.ofExcept (site.getObjValAs? String "location")
          let producer ← IO.ofExcept (site.getObjValAs? String "producer")
          let required ← IO.ofExcept (site.getObjValAs? String "required")
          pure ({r with site := some location},some (producer,required))
        minimize s (accept r expected)
      else pure s
      discard <| IO.ofExcept ((← IO.ofExcept s.admit).reachable root)
      writeSnapshot s out
      IO.println out.toString
      return (0 : UInt32)
    unless ["inspect","compare","replay","probe"].contains mode do throw (IO.userError usage)
    let p ← IO.ofExcept input.admit
    let result ← if mode == "probe" then do
      let admissionNs := (← IO.monoNanosNow) - start
      let capture ← if let some out := r.saveCase then do
        let snapshot := (← IO.ofExcept (input.capture r (some p))).withProbe r.toProbeInput
        writeSnapshot snapshot out
        pure (some (out,snapshot))
      else pure none
      let (run,failure) ← probe p r
      let mut result := run.setObjVal! "coreAdmissionNs" (toJson admissionNs)
      if let some (out,snapshot) := capture then
        if failure.isSome then writeSnapshot (snapshot.withProbe r.toProbeInput failure) out
        result := result.setObjVal! "savedCase" (toJson out.toString)
      if let some out := r.output then IO.FS.writeFile out (result.pretty ++ "\n") else IO.println result.pretty
      return (if failure.isNone then 0 else 1 : UInt32)
    else if mode == "compare" then do
      unless flags.contains "--without" do
        throw (IO.userError "select an optional pass with --without")
      let baseline ← observation p {r with options := {}}
      diff baseline (← observation p r)
    else observation p r
    if let some out := r.output then IO.FS.writeFile out (result ++ "\n") else IO.println result
    return (0 : UInt32)
  catch e => IO.eprintln (toString e); return (1 : UInt32)

end Vive.Compiler.Opt
