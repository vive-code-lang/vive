import Colang.Memory

/-!
A single-shot asynchronous read owns a stable allocation from staging through receipt of its
target completion. The cancellation request and the target have distinct completion tags.
The adapter model exposes the actual bytes written by the device so we can state exactly
what a real backend must guarantee about its count.
-/

namespace Colang.Io

open Colang.Memory (Span Layout Loan Store)

inductive Result where
  | read (count : Nat)
  | error (code : Nat)
  deriving DecidableEq, Repr

def Result.initialized : Result → Nat
  | .read n => n
  | .error _ => 0

inductive Transfer where
  | data (bytes : List UInt8)
  | failed (code : Nat)

def Transfer.bytes : Transfer → List UInt8
  | .data bs => bs
  | .failed _ => []

def Transfer.result : Transfer → Result
  | .data bs => .read bs.length
  | .failed code => .error code

@[simp] theorem transfer_count (t : Transfer) : t.result.initialized = t.bytes.length := by
  cases t <;> rfl

structure Tags where
  target : Nat
  cancel : Nat
  distinct : target ≠ cancel

def Tags.make? (target cancel : Nat) : Option Tags :=
  if h : target ≠ cancel then some ⟨target, cancel, h⟩ else none

structure Wire where
  tag : Nat
  result : Result
  deriving DecidableEq

inductive Packet where
  | target (result : Result)
  | cancelAck
  deriving DecidableEq

/-- Reject unrelated completion IDs and target counts that exceed the submitted extent. -/
def decode (tags : Tags) (span : Span) (wire : Wire) : Option Packet :=
  if wire.tag = tags.target then
    if wire.result.initialized ≤ span.len then some (.target wire.result) else none
  else if wire.tag = tags.cancel then some .cancelAck else none

@[simp] theorem decode_ack (tags : Tags) (s : Span) (r : Result) :
    decode tags s ⟨tags.cancel, r⟩ = some .cancelAck := by
  simp [decode, Ne.symm tags.distinct]

@[simp] theorem decode_target (tags : Tags) (s : Span) (r : Result) (h : r.initialized ≤ s.len) :
    decode tags s ⟨tags.target, r⟩ = some (.target r) := by simp [decode, h]

inductive Phase where
  | owned
  | staged
  | pending (abandoned : Bool)
  | posted (abandoned : Bool) (result : Result)
  | returned (result : Result)
  | released
  deriving DecidableEq, Repr

/-- Public indexed operations. Staging takes custody before submitting. Once submission
    succeeds, losing the caller's ticket sets the abandoned bit and keeps the buffer live. -/
inductive Step (span : Span) : Phase → Phase → Type where
  | stage : Step span .owned .staged
  | publish : Step span .staged (.pending false)
  | submitFailed : Step span .staged .owned
  | dropOwned : Step span .owned .released
  | dropStaged : Step span .staged .released
  | abandon : Step span (.pending false) (.pending true)
  | cancelAck (p : Phase) (status : Result) : Step span p p
  | deviceDone (a : Bool) (t : Transfer) (bounded : t.bytes.length ≤ span.len) :
      Step span (.pending a) (.posted a t.result)
  | abandonPosted (r : Result) : Step span (.posted false r) (.posted true r)
  | receive (r : Result) : Step span (.posted false r) (.returned r)
  | reap (r : Result) : Step span (.posted true r) .released
  | dropReturned (r : Result) : Step span (.returned r) .released

/-- Independent machine. Freeing an allocation does not release the device's pointer.
    A raw program can therefore produce a dangling DMA, even though the typed API cannot. -/
structure Raw where
  mapping : Option Span
  device : Option Span
  completion : Option Wire
  bytes : List UInt8
  deriving DecidableEq

inductive Action where
  | idle
  | submit
  | free
  | acknowledge (w : Wire)
  | dma (t : Transfer)
  | consume (r : Result) (returnToCaller : Bool)

def Step.erase (tags : Tags) : Step s p q → Action
  | .stage | .submitFailed | .abandon | .abandonPosted _ => .idle
  | .publish => .submit
  | .dropOwned | .dropStaged | .dropReturned _ => .free
  | .cancelAck _ status => .acknowledge ⟨tags.cancel, status⟩
  | .deviceDone _ t _ => .dma t
  | .receive r => .consume r true
  | .reap r => .consume r false

inductive Fault where
  | unmapped | outOfBounds | missingCompletion | wrongCompletion
  deriving DecidableEq, Repr

def execute (tags : Tags) (span : Span) (m : Raw) : Action → Except Fault Raw
  | .idle => .ok m
  | .submit => match m.mapping with
      | some dest => .ok { m with device := some dest }
      | none => .error .unmapped
  | .free => .ok { m with mapping := none, bytes := [] }
  | .acknowledge w =>
      if decode tags span w = some .cancelAck then .ok m else .error .wrongCompletion
  | .dma t => match m.device with
      | none => .error .unmapped
      | some dest =>
          if m.mapping ≠ some dest then .error .unmapped
          else if t.bytes.length ≤ dest.len then
            .ok { m with device := none, completion := some ⟨tags.target, t.result⟩, bytes := t.bytes }
          else .error .outOfBounds
  | .consume r keep => match m.completion with
      | none => .error .missingCompletion
      | some w =>
          if decode tags span w ≠ some (.target r) then .error .wrongCompletion
          else if keep then .ok { m with completion := none }
          else .ok { m with mapping := none, completion := none, bytes := [] }

private def Phase.mapping (s : Span) : Phase → Option Span
  | .released => none
  | _ => some s

private def Phase.device (s : Span) : Phase → Option Span
  | .pending _ => some s
  | _ => none

private def Phase.completion (tags : Tags) : Phase → Option Wire
  | .posted _ r => some ⟨tags.target, r⟩
  | _ => none

def Models (tags : Tags) (s : Span) (p : Phase) (m : Raw) : Prop :=
  m.mapping = p.mapping s ∧ m.device = p.device s ∧ m.completion = p.completion tags ∧
  match p with
  | .posted _ r | .returned r => m.bytes.length = r.initialized ∧ r.initialized ≤ s.len
  | _ => True

def initial (s : Span) : Raw := ⟨some s, none, none, []⟩

theorem initial_models (tags : Tags) (s : Span) : Models tags s .owned (initial s) :=
  ⟨rfl, rfl, rfl, trivial⟩

/-- Includes any ordering of cancellation acknowledgments relative to the actual target
    completion, and abandonment on either side of publication or delivery. -/
theorem step_sound {tags : Tags} {s : Span} {p q : Phase} {m : Raw}
    (op : Step s p q) (valid : Models tags s p m) :
    ∃ next, execute tags s m (op.erase tags) = .ok next ∧ Models tags s q next := by
  cases op <;>
    simp_all [Step.erase, execute, Models, Phase.mapping, Phase.device, Phase.completion]

inductive Trace (s : Span) : Phase → Phase → Type where
  | stop : Trace s p p
  | cons : Step s p q → Trace s q r → Trace s p r

def Trace.run (tags : Tags) (m : Raw) : Trace s p q → Except Fault Raw
  | .stop => .ok m
  | .cons op rest => (execute tags s m (op.erase tags)).bind (fun next => rest.run tags next)

theorem trace_sound {tags : Tags} {s : Span} {p q : Phase} (tr : Trace s p q)
    {m : Raw} (valid : Models tags s p m) :
    ∃ next, tr.run tags m = .ok next ∧ Models tags s q next := by
  induction tr generalizing m with
  | stop => exact ⟨_, rfl, valid⟩
  | cons op rest ih =>
    obtain ⟨middle, stepOK, midValid⟩ := step_sound op valid
    obtain ⟨final, runOK, finalValid⟩ := ih midValid
    exact ⟨final, by simpa [Trace.run, stepOK] using runOK, finalValid⟩

def Result.view (r : Result) (span : Span) : Loan :=
  ⟨{ span with len := r.initialized }, .read⟩

def callerRead? (span : Span) : Phase → Option Loan
  | .returned r => some (r.view span)
  | _ => none

/-- While the device holds a pointer, the same backing span is still mapped and
    the caller cannot obtain a read view. Only a target completion exits this phase. -/
theorem device_pin {tags : Tags} {s : Span} {p : Phase} {m : Raw}
    (h : Models tags s p m) (active : m.device.isSome) :
    (∃ abandoned, p = .pending abandoned) ∧ m.mapping = m.device ∧ callerRead? s p = none := by
  cases p <;> simp_all [Models, Phase.mapping, Phase.device, Phase.completion, callerRead?]

/-- Every access granted by the returned loan reads an actual initialized byte and
    is in bounds in the shared raw memory machine. This includes short and failed reads. -/
theorem returned_access {tags : Tags} {s : Span} {r : Result} {m : Raw}
    (h : Models tags s (.returned r) m) {sizes : Layout} (fits : s.fits sizes)
    {op : Memory.Instr} (allowed : (r.view s).allows op) (heap : Store) :
    op.action = .load ∧ (∃ b, m.bytes[op.index]? = some b) ∧
    ∃ after word, Memory.step? sizes heap (op.erase (r.view s)) = some (after, word) := by
  obtain ⟨_, _, _, initialized, bound⟩ := h
  have index : op.index < r.initialized := allowed.1
  have actual : op.index < m.bytes.length := by omega
  have inside : (r.view s).span.within s := by
    simp [Result.view, Memory.Span.within, bound]
  have read : op.action = .load := by
    have grants := allowed.2
    cases e : op.action <;> simp_all [Result.view, Memory.Loan.grants, Memory.Action.mode]
  exact ⟨read, ⟨_, List.getElem?_eq_getElem actual⟩,
    Memory.access_noFault heap (Memory.Span.within_fits inside fits) allowed⟩

namespace Example

private def tags : Tags := ⟨91, 92, by decide⟩
private def buf : Span := ⟨4, 8, 4⟩
private def short : Transfer := .data [7, 9]

-- Submission can fail or lose its caller before the kernel took the pointer.
example : (Trace.cons (s := buf) .stage (.cons .submitFailed (.cons .dropOwned .stop))).run tags (initial buf)
    = .ok ⟨none, none, none, []⟩ := rfl
example : (Trace.cons (s := buf) .stage (.cons .dropStaged .stop)).run tags (initial buf)
    = .ok ⟨none, none, none, []⟩ := rfl

-- An acknowledgment arrives first. Cleanup waits for the target's own receipt.
private def abandonedRead : Trace buf .owned .released :=
  .cons .stage (.cons .publish (.cons .abandon (.cons (.cancelAck _ (.read 0))
    (.cons (.deviceDone true short (by decide)) (.cons (.reap _) .stop)))))

example : abandonedRead.run tags (initial buf) = .ok ⟨none, none, none, []⟩ := rfl

-- The target wins the race. It returns two bytes from a four-byte destination.
private def shortRead : Trace buf .owned (.returned (.read 2)) :=
  .cons .stage (.cons .publish (.cons (.deviceDone false short (by decide))
    (.cons (.receive _) (.cons (.cancelAck _ (.error 2)) .stop))))

example : shortRead.run tags (initial buf) = .ok ⟨some buf, none, none, [7, 9]⟩ := rfl
example : (Result.read 2).view buf |>.allows ⟨1, .load⟩ := by decide
example : ¬ ((Result.read 2).view buf).allows ⟨2, .load⟩ := by decide
example : decode tags buf ⟨91, .read 5⟩ = none := rfl
example : decode tags buf ⟨99, .read 1⟩ = none := rfl

-- The tempting implementation frees on a cancel acknowledgment. Its next real device
-- access fails even though the request ID and the byte count are both valid.
private def earlyFree : Except Fault Raw := do
  let m ← execute tags buf (initial buf) .submit
  let m ← execute tags buf m (.acknowledge ⟨tags.cancel, .read 0⟩)
  let m ← execute tags buf m .free
  execute tags buf m (.dma short)

example : earlyFree = .error .unmapped := rfl

end Example

end Colang.Io
