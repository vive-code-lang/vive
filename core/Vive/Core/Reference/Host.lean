import Vive.Core.HostEntry
import Vive.Core.SSA.Build
import Vive.Core.KeyLower
import Vive.Core.Reference.Scheduler
import Vive.Core.Reference.ObjectCodec.Carrier

/-! Host entries for the reference machine prepare checked procedures and run
    them with scalar, borrowed or opaque inputs. -/
namespace Vive.Core

/-- External buffers are borrowed, not allocations owned by the program. -/
inductive HostInput where
  | boolean (b : Bool) | text (s : String) | record (name : String) (fields : List HostInput) | slice (items : List HostInput)
  | word (n : UInt64) | span (words : Subarray UInt64) | bytes (data : ByteArray) | mutbytes (data : ByteArray)
  | fp (p : IEEE.Precision) (bits : IEEE.Raw p)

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

def prepareHostEntry (p : Checked) (name : String) : Result HostEntry := do
  let p := (← lowerKeys p name).declineAssembly
  if let some foreign := p.procs.find? (·.decl.nativeLeaf.isSome) then
    throw s!"reference execution does not support trusted foreign leaf '{foreign.decl.name}'"
  let proc ← findProc p name
  Capabilities.checkCallableRoot p proc.decl.name
  let vacant ← proc.decl.hostEntryResults (byteSlices := true)
  let outputs := proc.decl.withHostExit true vacant.length fun live => vacant.filter fun (s,_) => live s
  return ⟨p, proc, outputs, (proc.decl.args.filter (·.live)).length, .select p⟩

/-- Bind a host value against its checked declaration. Nested strings share
    the call's byte-region table, and record fields follow declaration order. -/
def bindHostInput (p : Checked) (ty : Ty) (input : HostInput)
    (regions : Array ByteArray) : Result (Value × Array ByteArray) := do
  let bytes := fun (data : ByteArray) => (Value.byteView ⟨regions.size,0,data.size⟩, regions.push data)
  match ty, input with
  | .word, .word n => return (.word n,regions)
  | .integer _, .word n | .octet, .word n =>
    let d := ty.intDomain?.get!
    let value := d.rep.decode n
    unless intWord value == n && d.contains value do throw s!"host integer is outside {ty.spelling}"
    return (integerValue d n,regions)
  | .span, .span words => return (.span words,regions)
  | .bytes, .bytes data | .packedBytes false _, .bytes data
  | .mutbytes, .mutbytes data | .packedBytes true _, .mutbytes data => return bytes data
  | .boolean, .boolean b => return (.word (if b then 1 else 0),regions)
  | .host .text, .text s => return bytes s.toUTF8
  | .host (.record name), .record actual fields =>
    let some r := p.records.find? (·.name == name) | throw s!"unknown host record '{name}'"
    unless name == actual && fields.length == r.fields.length do throw s!"expected the fields of '{name}'"
    let mut values := []
    let mut memory := regions
    for pair in r.fields.zip fields do
      let (v,next) ← bindHostInput p pair.1.ty pair.2 memory
      values := v :: values
      memory := next
    return (.reference (.record values.reverse),memory)
  | _, .slice items =>
    let some elem := ty.hostElement? | throw s!"expected {ty.spelling} host input"
    let mut values := #[]
    let mut memory := regions
    for item in items do
      let (v,next) ← bindHostInput p elem item memory
      values := values.push v
      memory := next
    return (.slice values 0 values.size,memory)
  | .fp p, .fp q bits =>
    unless p == q do throw s!"expected {p.spelling} host input"
    return (.fp q bits,regions)
  | _, _ => throw s!"expected {ty.spelling} host input"
termination_by sizeOf input
decreasing_by
  · simp_wf
    have := List.sizeOf_lt_of_mem (List.of_mem_zip ‹(pair.1, pair.2) ∈ r.fields.zip fields›).2
    omega
  · simp_wf
    have := List.sizeOf_lt_of_mem ‹item ∈ items›
    omega

/-- Construct the fresh argument frame and its external byte regions. -/
@[inline] def HostEntry.bind (entry : HostEntry) (inputs : List HostInput) : Result (Slots × Memory) := do
  unless entry.inputCount == inputs.length do throw s!"value entry expects {entry.inputCount} input(s)"
  let mut args := #[]
  let mut regions := entry.program.byteData.map ByteArray.mk
  let mut remaining := inputs
  for slot in entry.proc.decl.args do
    if slot.live then
      let input :: rest := remaining | throw "missing host input"
      remaining := rest
      let (value,next) ← (bindHostInput entry.program slot.ty input regions).mapError fun e => s!"'{slot.name}': {e}"
      args := args.push (some value)
      regions := next
    else args := args.push none
  return (args, { regions })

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

theorem HostEntry.invokes (made : prepareHostEntry p name = .ok entry) :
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
