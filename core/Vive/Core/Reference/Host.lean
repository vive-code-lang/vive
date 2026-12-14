import Vive.Core.Reference.Host.Input
import Vive.Core.HostEntry
import Vive.Core.SSA.Build
import Vive.Core.KeyLower
import Vive.Core.Reference.Scheduler
import Vive.Core.Reference.ObjectCodec.Carrier

/-! Host entries for the reference machine prepare checked procedures and run
    them with scalar, borrowed or opaque inputs. -/
namespace Vive.Core

structure RunReport where
  ok : Bool
  /-- All named scalar results in formal order on success, empty otherwise. -/
  outputs : List (String × UInt64)
  allocationsAttempted : Nat
  ownersCreated : Nat
  ownersReleased : Array Nat
  elementsHeld : Nat
  fault : Option String := none
  deriving Repr

def RunReport.word (r : RunReport) : Option UInt64 :=
  match r.outputs with | [(_, w)] => some w | _ => none

/-- An ordinary refusal returns to the caller; a fault has already unwound
    the entire value program and is reported to its host. -/
def RunReport.returned (r : RunReport) : Result (Bool × Option UInt64) := do
  if let some message := r.fault then throw message
  if r.ok && r.word.isNone then throw "expected a single word result"
  return (r.ok, r.word)

open Reference Reference.Machine

structure OpaqueRunReport where
  ok : Bool
  slots : Reference.Slots
  dropped : Array (String × Nat)
  allocationsAttempted : Nat
  elementsHeld : Nat

/-- Privileged typed model entry. Values are logical custody witnesses supplied
    by an offline harness, not raw host pointers or serializable Rust payloads. -/
def runOpaqueObserved (p : Checked) (name : String) (inputs : Reference.Slots)
    (fuel : Nat := 100000) (policy : RunPolicy := {}) : Result OpaqueRunReport := do
  let p := (← lowerKeys p name).declineAssembly
  if let some foreign := p.procs.find? (·.decl.nativeLeaf.isSome) then
    throw s!"opaque reference execution does not support foreign leaf '{foreign.decl.name}'"
  if (← p.faultingProcs).contains name then throw "opaque reference profile rejects reachable Fault"
  let proc ← findProc p name
  unless inputs.size == proc.decl.args.length do throw "opaque reference entry arity mismatch"
  for (slot, i) in proc.decl.args.zipIdx do
    unless inputs[i]!.isSome == slot.live do throw s!"opaque reference entry occupancy mismatch at {slot.name}"
  let (stop, mem) ← Scheduler.callable p proc inputs policy fuel { regions := p.byteData.map ByteArray.mk }
  match stop with
  | .returned ok slots => return ⟨ok, slots, mem.hostReleased, mem.attempts, mem.held⟩
  | .fault message => throw message

/-- A specialized public Reference entry, reusable across independent host calls. -/
structure HostEntry where
  private mk ::
  program : Checked
  proc : CheckedProc
  private outputs : List (Slot × Nat)
  private inputCount : Nat
  private engine : Scheduler.Engine

def prepareHostEntry (p : Checked) (name : String) (objects := false)
    (select := fun p n => lowerKeys p n) : Result HostEntry := do
  let p := (← select p name).declineAssembly
  if let some foreign := p.procs.find? (·.decl.nativeLeaf.isSome) then
    throw s!"reference execution does not support trusted foreign leaf '{foreign.decl.name}'"
  let proc ← findProc p name
  Capabilities.checkCallableRoot p proc.decl.name
  let vacant ← proc.decl.hostEntryResults (objects := objects) (byteSlices := true)
  let outputs := proc.decl.withHostExit true vacant.length fun live => vacant.filter fun (s,_) => live s
  return ⟨p, proc, outputs, (proc.decl.args.filter (·.live)).length, .select p⟩

/-- Construct the fresh argument frame and its external byte regions. -/
@[inline] def HostEntry.bindWith (entry : HostEntry) (inputs : List α)
    (read : Slot → α → Array ByteArray → Result (Value × Array ByteArray)) : Result (Slots × Memory) := do
  unless entry.inputCount == inputs.length do throw s!"value entry expects {entry.inputCount} input(s)"
  let mut args := #[]
  let mut regions := entry.program.byteData.map ByteArray.mk
  let mut remaining := inputs
  for slot in entry.proc.decl.args do
    if slot.live then
      let input :: rest := remaining | throw "missing host input"
      remaining := rest
      let (value,next) ← read slot input regions
      args := args.push (some value)
      regions := next
    else args := args.push none
  return (args, { regions })

@[inline] def HostEntry.bind (entry : HostEntry) (inputs : List HostInput) : Result (Slots × Memory) :=
  entry.bindWith inputs fun slot input regions =>
    (bindHostInput entry.program slot.ty input regions).mapError fun e => s!"'{slot.name}': {e}"

/-- Observe a terminal frame and the external regions after its last write. -/
@[inline] def HostEntry.report (entry : HostEntry) (stop : Stop) (mem : Memory) : Result (RunReport × Array ByteArray) := do
  let (ok, words, fault) ← match stop with
    | .returned true slots => do
      let words ← entry.outputs.mapM fun (s,i) => do return (s.name, ← readScalar slots i)
      pure (true, words, none)
    | .returned false _ => pure (false, [], none)
    | .fault message => pure (false, [], some message)
  let hostRegions := if entry.program.byteData.isEmpty then mem.regions
    else mem.regions.extract entry.program.byteData.size mem.regions.size
  return (⟨ok, words, mem.attempts, mem.owners, mem.released, mem.held, fault⟩, hostRegions)

/-- Run on the originally selected workers with the preflight cached at preparation. -/
def HostEntry.invoke (entry : HostEntry) (args : Slots) (policy : RunPolicy)
    (fuel : Nat) (memory : Memory) : Result (Stop × Memory) :=
  entry.engine.run entry.program entry.proc args policy fuel memory

theorem HostEntry.invokes (made : prepareHostEntry p name objects select = .ok entry) :
    entry.invoke args policy fuel memory = Scheduler.callable entry.program entry.proc args policy fuel memory := by
  unfold prepareHostEntry at made
  obtain ⟨g,_,made⟩ := Result.bind_ok made
  simp only [pure_bind] at made
  split at made
  · cases made
  · obtain ⟨proc,_,made⟩ := Result.bind_ok made
    obtain ⟨_,ok,made⟩ := Result.bind_ok made
    obtain ⟨_,_,made⟩ := Result.bind_ok made
    cases made
    exact Scheduler.Engine.admitted ok

/-- Run with fresh external byte regions, allocation policy, custody and fuel. A region
    outlives all callee frames, so preceding writes remain visible on refusal or fault. -/
def HostEntry.runObserved (entry : HostEntry) (inputs : List HostInput)
    (fuel : Nat := 100000) (policy : RunPolicy := {}) : Result (RunReport × Array ByteArray) := do
  let (args, initial) ← entry.bind inputs
  let (stop, mem) ← entry.invoke args policy fuel initial
  entry.report stop mem

/-- Run a public entry on host values. Returned regions follow byte-input order. -/
def runHostObserved (p : Checked) (name : String) (inputs : List HostInput)
    (fuel : Nat := 100000) (policy : RunPolicy := {}) : Result (RunReport × Array ByteArray) := do
  (← prepareHostEntry p name).runObserved inputs fuel policy

/-- Scalar entries retain the original word-only interface. -/
def runWordsObserved (p : Checked) (name : String) (inputs : List UInt64)
    (fuel : Nat := 100000) (policy : RunPolicy := {}) : Result RunReport := do
  let d := (← findProc p name).decl
  discard <| d.wordEntryResult
  let count := (d.args.filter (·.live)).length
  unless count == inputs.length do throw s!"value entry expects {count} word input(s)"
  return (← runHostObserved p name (inputs.map HostInput.word) fuel policy).1

def runWords (p : Checked) (name : String) (inputs : List UInt64) (fuel : Nat := 100000) :
    Result (Bool × Option UInt64) := do
  (← runWordsObserved p name inputs fuel).returned

end Vive.Core
