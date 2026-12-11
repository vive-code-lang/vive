import Vive.Compiler.CommandSource
import Vive.Compiler.LoopReport
import Vive.Compiler.Options
import Vive.Compiler.Reference
import Vive.Compiler.Opt.Inspect
import Vive.Compiler.Opt.Reduce
import Vive.Compiler.Opt.Probe

namespace Vive.Compiler.Opt
open Core Lean

def usage := "vive opt (inspect|compare|repro|replay|refresh|edit|reduce|probe) FILE [ROOT] [--proc NAME] [--at PC|line:N|SOURCE] [--through STAGE] [--without PASS] [--emit ssa|bounds|c|reference] [--out FILE] [--keep proved|kept|mismatch] [--expect JSON] [--save-case FILE.vir] [--oracle EXECUTABLE] [--json] [-- INPUTS...]"

private def loops (p : Checked) (r : Request) (options : Optimizer.Options) : IO String := do
  let lines ← IO.mkRef #[]
  let request : LoopReport.Request := {root := r.root, instanceName := r.worker, json := r.json, trusted := r.trusted}
  let status ← LoopReport.runChecked p request r.policy options (fun line => lines.modify (·.push line))
  unless status == 0 do throw (IO.userError "loop inspection failed")
  return String.intercalate "\n" (← lines.get).toList

/-- Select the input once, then observe the requested pass settings independently. -/
private def observation (entry : Root) (r : Request) : IO (Optimizer.Options → IO String) := do
  let p := entry.program
  if r.emit == "c" || r.stage == "c" then
    return fun options => IO.ofExcept (cSource p {r with options})
  if r.emit == "reference" then
    let result ← IO.ofExcept do
      if let .ok abi := HostCall.prepare p r.root r.inputs then return (← abi.reference p r.root).compress
      Compiler.reference p (r.root :: r.inputs)
    return fun _ => pure result
  if r.stage == "loops" then return loops p r
  let r := if r.emit == "bounds" then {r with stage := "bounds"} else r
  let selection ← IO.ofExcept (entry.select r.worker)
  return fun options => do
    let result ← IO.ofExcept (selection.inspect {r with options})
    return if r.json then (toJson result).pretty else result.text r.site.isSome options.differenceBounds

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

private def accept (r : Request) (expected : Option BoundDecision) (s : Snapshot) (entry : Root) : IO (Option Snapshot) := do
  if let some oracle := r.oracle then
    return ← IO.FS.withTempDir fun dir => do
      let path := dir / "candidate.vir"
      writeSnapshot s path
      let result ← IO.Process.output {cmd := oracle, args := #[path.toString,r.root] ++ r.inputs.toArray}
      if result.exitCode > 1 then throw (IO.userError s!"oracle failed ({result.exitCode}): {result.stderr}")
      return if result.exitCode == 0 then some s else none
  if r.predicate == "mismatch" then
    let p := entry.program
    unless (HostCall.prepare p r.root r.inputs >>= fun abi => abi.reference p r.root).isOk do return none
    let (_, some failure) ← probe p r | return none
    if let some previous := s.probe?.bind (·.failure) then
      unless previous.sameSymptom failure do return none
    return some (s.withProbe r.toProbeInput (some failure))
  let .ok rows := entry.boundDecisions r | return none
  let keep := rows.any fun row => row.proved == (r.predicate == "proved") &&
    expected.all fun want => row.producer == want.producer && row.required == want.required
  return if keep then some s else none

private def updateSnapshot (mode : String) (input : ProgramInput) (r : Request) : IO Snapshot := do
  let s ← IO.ofExcept (input.capture r)
  let linked ← IO.ofExcept s.link
  let r ← if input matches .snapshot _ then IO.ofExcept (linked.resolveWorker r) else pure r
  let (s,linked) ← match mode with
    | "refresh" => pure ({s with frames := linked.frames},linked)
    | "edit" => do
      let some replacement := r.replacement | throw (IO.userError "supply --replace INSTRUCTION")
      pure (← IO.ofExcept (s.edit linked r replacement),linked)
    | "reduce" => do
      unless r.site.isSome || r.oracle.isSome || r.predicate == "mismatch" do throw (IO.userError "select a bounds symptom with --at or supply --oracle")
      let checked ← IO.ofExcept (linked.admit s.frames)
      let (r,expected) ← if r.oracle.isSome || r.predicate == "mismatch" then pure (r,none) else do
        let [site] ← IO.ofExcept (checked.boundDecisions r)
          | throw (IO.userError "select one access for reduction")
        pure ({r with site := some site.location},some site)
      minimize s linked checked (accept r expected)
    | _ => pure (s,linked)
  let result ← IO.ofExcept (linked.admit s.frames)
  discard <| IO.ofExcept result.concrete.get
  return s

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
    let start ← IO.monoNanosNow
    let input ← if let some s := saved then pure (ProgramInput.snapshot s)
      else pure <| ProgramInput.files (← CommandSource.capture path native.modules).files
    if ["repro","refresh","edit","reduce"].contains mode then
      let some out := r.output | throw (IO.userError "supply --out FILE.vir")
      let s ← updateSnapshot mode input r
      writeSnapshot s out
      IO.println out.toString
      return (0 : UInt32)
    unless ["inspect","compare","replay","probe"].contains mode do throw (IO.userError usage)
    let (r,entry) ← IO.ofExcept (input.admit r)
    let p := entry.program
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
    else do
      if mode == "compare" && !flags.contains "--without" then
        throw (IO.userError "select an optional pass with --without")
      let observe ← observation entry r
      if mode == "compare" then diff (← observe {}) (← observe r.options)
      else observe r.options
    if let some out := r.output then IO.FS.writeFile out (result ++ "\n") else IO.println result
    return (0 : UInt32)
  catch e => IO.eprintln (toString e); return (1 : UInt32)

end Vive.Compiler.Opt
