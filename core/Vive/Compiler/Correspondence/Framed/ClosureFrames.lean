-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Names
import Vive.Compiler.Correspondence.Framed.EditCall.Relay
import Vive.Surface.Frame.Closure.Environment

/-! The lexical plan for a lifted frame keeps the visible candidates
    and the modes requested while reading the child. Its signature is
    computed from those facts and the written header. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface.Frame.Closure (Capture)
abbrev Receiver := Surface.Frame.Closure.Environment

structure CapturePlan where
  available : List Capture
  uses : Requests

def CapturePlan.selected (p : CapturePlan) : List Capture :=
  p.available.filterMap fun c => p.uses.modes[c.name]?.map fun mode => {c with mode}

/-- Every captured field has an enclosing place and a recorded use. -/
theorem CapturePlan.selected_iff (p : CapturePlan) :
    c ∈ p.selected ↔ ∃ original ∈ p.available,
      ∃ mode, p.uses.modes[original.name]? = some mode ∧ c = {original with mode} := by
  simp only [selected, List.mem_filterMap]
  constructor
  · rintro ⟨old, member, chosen⟩
    cases got : p.uses.modes[old.name]? with
    | none => simp [got] at chosen
    | some m => exact ⟨old, member, m, got, by simpa [got] using chosen.symm⟩
  · rintro ⟨old, member, m, got, rfl⟩
    exact ⟨old, member, by simp [got]⟩

def provenance (c : Capture) := (c.name, c.actual, c.ty)

theorem CapturePlan.ordered (p : CapturePlan) :
    p.selected.map provenance = (p.available.filter (fun c => p.uses.modes[c.name]?.isSome)).map provenance := by
  rcases p with ⟨xs, uses⟩
  unfold selected
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    cases h : uses.modes[c.name]? <;> simp [h, provenance, ih]

abbrev captureFormal := Capture.formal

def captureFields (xs : List Capture) := xs.map Capture.field

private def individuals (xs : List Capture) := xs.filter (!·.grouped)

private theorem columns (xs : List Capture) :
    ((captureFields xs).filterMap fun | .slot f => some f | _ => none) = (individuals xs).map captureFormal := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.grouped <;> simpa [captureFields,Capture.field,individuals,h] using ih

def readonlyPositions (xs : List Capture) (start : Nat) :=
  ((individuals xs).zipIdx start).filterMap fun (x, i) => if x.mode == .read then some i else none

/-- A lifted worker appends the selected slots and storage groups.
    Shared individual captures require read-only positions. -/
theorem signature_fields (sig : Source.Signature) (xs : List Capture) (env : Option Surface.Frame.Closure.Environment) :
    let frame := Surface.Frame.Closure.signature sig xs env
    frame.entry = sig.entry ++ captureFields xs ∧
    frame.requiredReadOnly = sig.requiredReadOnly ++ readonlyPositions xs sig.formals.length := by
  have entry : (Surface.Frame.Closure.signature sig xs env).entry = sig.entry ++ captureFields xs := rfl
  refine ⟨entry,?_⟩
  have slots : (Surface.Frame.Closure.signature sig xs env).formals = sig.formals ++ (individuals xs).map captureFormal := by
    rw [Source.Signature.formals,entry,List.filterMap_append]
    exact congrArg (sig.formals ++ ·) (columns xs)
  unfold Source.Signature.requiredReadOnly
  simp only [slots,List.zipIdx_append,List.filterMap_append,Nat.zero_add]
  congr 1
  rw [List.zipIdx_map,List.filterMap_map]
  unfold readonlyPositions
  congr 1
  funext pair
  obtain ⟨x,i⟩ := pair
  cases h : x.mode == .read <;> cases e : x.mode == .edit <;> simp [Function.comp_def,captureFormal,Capture.formal,Surface.Frame.CallMode.captured,h,e]

def exitAt (sig : Source.Signature) (ok : Bool) := if ok then sig.ok else sig.err

def retainedAt (env : Option Receiver) (ok : Bool) (c : Capture) :=
  env.any (fun e => e.retains (exitAt e.call.frame ok)) || c.mode != .take

/-- The receiver's postcondition can retain a taken field. Inherited
    exits keep their form exactly when every captured field survives. -/
theorem signature_exit (sig : Source.Signature) (xs : List Capture) (env : Option Receiver) (ok : Bool) :
    let old := exitAt sig ok
    exitAt (Surface.Frame.Closure.signature sig xs env) ok =
      if old.inheritEntry ∧ ∀ c ∈ xs, retainedAt env ok c then old
      else ⟨false, old.tokens sig.entry ++ (xs.filter (retainedAt env ok)).map Capture.role⟩ := by
  cases ok <;> simp [Surface.Frame.Closure.signature, exitAt, retainedAt, List.length_filter_eq_length_iff] <;> rfl

theorem signature_modes (sig : Source.Signature) (xs : List Capture) (env : Option Receiver) :
    (Surface.Frame.Closure.signature sig xs env).logical =
      sig.logical.map fun l => {l with
        consumed := .ofList (l.consumed.names ++ (xs.filter (·.mode == .take)).map (·.name))} := rfl

inductive FrameOrigin where
  | authored
  | lifted (header : Source.Signature) (captures : CapturePlan) (receiver : Option Receiver)
  | adapter (receiver : Receiver)
  | resident (assignment : EditorSource) (row value : String)
  | octets (assignment : WrittenStore) (frame : Source.Signature)
  | siblings (site : Surface.Site) (frame : Source.Signature)
  | relay (call : EditCall.Relay)

def FrameOrigin.signature (header : Source.Signature) : FrameOrigin → Source.Signature
  | .authored => header
  | .relay call => call.signature
  | .lifted written plan receiver => Surface.Frame.Closure.signature written plan.selected receiver
  | .adapter receiver => {receiver.call.frame with member := none}
  | .octets _ frame | .siblings _ frame => frame
  | .resident assignment row value => assignment.signature row value

end Vive.Compiler.Correspondence.Framed
