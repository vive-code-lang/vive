import Vive.Values.KeyLower
import Vive.Values.Reference.Machine

/-! Host entries for the reference machine prepare checked procedures and run
    them with scalar, borrowed or opaque inputs. -/
namespace Vive.Values

/-- External buffers are borrowed, not allocations owned by the program. -/
inductive HostInput where
  | word (n : UInt64) | span (words : Subarray UInt64) | bytes (data : ByteArray) | mutbytes (data : ByteArray)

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
  let p ← lowerKeys p name
  if let some foreign := p.procs.find? (·.decl.foreignSymbol.isSome) then
    throw s!"opaque reference execution does not support foreign leaf '{foreign.decl.name}'"
  if (← p.faultingProcs).contains name then throw "opaque reference profile rejects reachable Fault"
  let proc ← findProc p name
  unless inputs.size == proc.decl.args.length do throw "opaque reference entry arity mismatch"
  for (slot, i) in proc.decl.args.zipIdx do
    unless inputs[i]!.isSome == slot.live do throw s!"opaque reference entry occupancy mismatch at {slot.name}"
  let (stop, mem) ← exec p policy fuel (frame proc inputs) [] { regions := p.byteData.map ByteArray.mk }
  match stop with
  | .returned ok slots => return ⟨ok, slots, mem.hostReleased, mem.attempts, mem.held⟩
  | .fault message => throw message

/-- A specialized public Reference entry, reusable across independent host calls. -/
structure HostEntry where
  private mk ::
  private program : Checked
  private proc : CheckedProc
  private outputs : List (Slot × Nat)
  private inputCount : Nat

def prepareHostEntry (p : Checked) (name : String) : Result HostEntry := do
  let p ← lowerKeys p name
  if let some foreign := p.procs.find? (·.decl.foreignSymbol.isSome) then
    throw s!"reference execution does not support trusted foreign leaf '{foreign.decl.name}'"
  let proc ← findProc p name
  if proc.decl.capabilities.used then throw "host word and view entries do not supply protocol grants"
  let outputs ← proc.decl.hostEntryResults
  return ⟨p, proc, outputs, (proc.decl.args.filter (·.live)).length⟩

/-- Run with fresh external byte regions, allocation policy, custody and fuel. A region
    outlives all callee frames, so preceding writes remain visible on refusal or fault. -/
def HostEntry.runObserved (entry : HostEntry) (inputs : List HostInput)
    (fuel : Nat := 100000) (policy : RunPolicy := {}) : Result (RunReport × Array ByteArray) := do
  unless entry.inputCount == inputs.length do throw s!"value entry expects {entry.inputCount} input(s)"
  let mut args := #[]
  let mut regions := entry.program.byteData.map ByteArray.mk
  let mut remaining := inputs
  for slot in entry.proc.decl.args do
    if slot.live then
      let input :: rest := remaining | throw "missing host input"
      remaining := rest
      match slot.ty, input with
      | .word, .word n => args := args.push (.some (.word n))
      | .span, .span words => args := args.push (.some (.span words))
      | .bytes, .bytes data | .mutbytes, .mutbytes data =>
        args := args.push (.some (.byteView ⟨regions.size, 0, data.size⟩))
        regions := regions.push data
      | _, _ => throw s!"'{slot.name}': expected {slot.ty.spelling} host input"
    else args := args.push none
  let (stop, mem) ← exec entry.program policy fuel (frame entry.proc args) [] { regions }
  let (ok, words, fault) ← match stop with
    | .returned true slots => do
      let words ← entry.outputs.mapM fun (s,i) => do return (s.name, ← readArg slots (.reg i))
      pure (true, words, none)
    | .returned false _ => pure (false, [], none)
    | .fault message => pure (false, [], some message)
  let hostRegions := if entry.program.byteData.isEmpty then mem.regions
    else mem.regions.extract entry.program.byteData.size mem.regions.size
  return (⟨ok, words, mem.attempts, mem.owners, mem.released, mem.held, fault⟩, hostRegions)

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

end Vive.Values
