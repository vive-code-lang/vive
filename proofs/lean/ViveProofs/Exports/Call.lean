-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter
import ViveProofs.Exports.Arguments

/-!
# Calling one emitted public scalar function

An out-of-domain C value refuses before calling the worker. On inputs
in the domains, the function simulates Reference for every instruction
budget. Refusal keeps the caller store, and success writes the single
declared result. Fuel exhaustion corresponds to an active C worker.
-/
namespace ViveProofs.Exports
open Vive.Core Native Native.ScalarC Reference Reference.Machine
open Vive.C.Scalar
open Renderer.Workers

abbrev Writable (ty : CType) (dst : Nat) (caller : Store) :=
  ∃ old, caller dst = some ⟨ty, old, true⟩

inductive Publication (ty : CType) (index dst : Nat) (caller : Store) (slots : Slots) : Bool → Store → Prop
  | refused : Publication ty index dst caller slots false caller
  | published (result : slots[index]? = some (some value)) (fit : ty.Fits n) (equal : Payload ty value n) :
      Publication ty index dst caller slots true (put caller dst ⟨ty, some n, true⟩)

theorem Publication.other (w : Publication ty i dst caller slots ok out) (diff : j ≠ dst) :
    out j = caller j := by
  cases w <;> simp [put,diff,Ne.symm diff]

/-- The observable value is present only on success. -/
def hostResult (dst : Nat) (ok : Bool) (caller : Store) : Option UInt64 :=
  if ok then ((caller dst).bind Cell.contents).map intWord else none

def sourceResult (index : Nat) (ok : Bool) (slots : Slots) : Option UInt64 :=
  if ok then slots[index]?.join.bind raw else none

theorem Publication.same (w : Publication ty i dst caller slots ok out) :
    hostResult dst ok out = sourceResult i ok slots := by
  cases w with
  | refused => rfl
  | published hit _ payload => simp [hostResult, sourceResult, hit, put, payload.1]

def Behavior (ty : CType) (i dst : Nat) (caller : Store) (m : Memory)
    (ref : Result (Stop × Memory)) : Status → Prop
  | .undefined => False
  | .running _ => ref = .error "value execution exhausted its instruction fuel"
  | .returned ok store => ∃ slots, ref = .ok (.returned ok slots, m) ∧ Publication ty i dst caller slots ok store

theorem Behavior.returned (h : Behavior ty i dst caller m ref native) (ran : ref = .ok (.returned ok slots, m)) :
    ∃ store, native = .returned ok store ∧ Publication ty i dst caller slots ok store := by
  rw [ran] at h
  cases native with
  | undefined => exact h.elim
  | running _ => cases h
  | returned next store =>
    obtain ⟨_,eq,w⟩ := h
    cases eq
    exact ⟨store,rfl,w⟩

variable (img : PublicImage p name unit family)

theorem rejects (bound : Carriers img.inputs xs) (bad : valid img.inputs xs = false) :
    runExport img.text img.image.definition.text xs dst caller fuel unit.unit.definitions = .returned false caller := by
  simp only [runExport, img.parsed, img.image.definition.parsed, Adapter.invoke, Adapter.start, if_pos img.called,
    preflight_correct img bound, bad]

/-- Lift a worker return into the copy through the result pointer.
    The result slot is present by the typing of the selected exit. -/
theorem publishes_as (born : SuppliedExit img.image.proc true slots)
    (live : Aligned img.image.definition.worker img.image.definition.worker.address work physical)
    (value : physical[img.inputs.length]? = slots[img.inputs.length]?)
    (canWrite : Writable img.adapter.result dst caller) :
    ∃ out, img.adapter.publish dst caller work = some out ∧
      Publication img.adapter.result img.inputs.length dst caller slots true out := by
  obtain ⟨u,slot⟩ := born _ _ img.destination img.shape.published
  obtain ⟨v,found,ty⟩ := result_type img
  obtain ⟨n,get,fit,payload⟩ := live.readParam (indexed img.image) found (value.trans slot)
  rw [ty] at fit payload get
  obtain ⟨_,writable⟩ := canWrite
  refine ⟨_,?_,.published slot fit payload⟩
  simp [guard, Adapter.publish, input_length, get, writable, Renderer.convert_id fit]

theorem publishes (born : SuppliedExit img.image.proc true slots)
    (live : Aligned img.image.definition.worker img.image.definition.worker.address work slots)
    (canWrite : Writable img.adapter.result dst caller) :
    ∃ out, img.adapter.publish dst caller work = some out ∧
      Publication img.adapter.result img.inputs.length dst caller slots true out :=
  publishes_as img born live rfl canWrite

theorem finish {view : Slots → Slots} (canWrite : Writable img.adapter.result dst caller)
    (value : ∀ slots : Slots, (view slots)[img.inputs.length]? = slots[img.inputs.length]?)
    (matched : AgreementFor view img.image.definition.worker img.image.definition.worker.address m ref step)
    (produces : Publishes img.image.proc ref) :
    Behavior img.adapter.result img.inputs.length dst caller m ref (img.adapter.finish dst caller step) := by
  cases step with
  | undefined => exact matched.elim
  | running _ => exact matched
  | returned ok store =>
    obtain ⟨slots,ran,same⟩ := matched
    cases ok with
    | false => exact ⟨slots,ran,.refused⟩
    | true =>
      obtain ⟨out,publish,w⟩ := publishes_as img (produces _ _ _ ran) same (value slots) canWrite
      simp only [Adapter.finish, publish]
      exact ⟨slots,ran,w⟩

variable (img : PublicImage p name unit)

/-- The C definitions in this export run with the public
    caller values and the worker's own automatic storage. -/
theorem behavior_within (mode : Vive.Compiler.Rendered.Groups.Mode) (img : PublicImage p name unit mode.family) (typed : Typing.WellTyped p name notes)
    (bound : Carriers img.inputs xs) (good : valid img.inputs xs)
    (canWrite : Writable img.adapter.result dst caller) (fuel : Nat) :
    ∃ n, fuel ≤ n ∧ n ≤ fuel*mode.width ∧ Behavior img.adapter.result img.inputs.length dst caller m
      (exec p policy n (frame img.image.proc (arguments img.inputs xs)) [] m)
      (runExport img.text img.image.definition.text xs dst caller fuel unit.unit.definitions) := by
  obtain ⟨n,lo,hi,agree,present⟩ := Renderer.Groups.unit_within (m := m) (policy := policy) mode img.image typed
    (initialized img bound) (entered img bound) fuel
  refine ⟨n,lo,hi,?_⟩
  simp only [runExport, img.parsed, img.image.definition.parsed, Adapter.invoke, Adapter.start, if_pos img.called,
    preflight_correct img bound, good]
  exact finish img canWrite (fun _ => Renderer.Groups.parameter img.image.certificate
    (List.getElem?_eq_some_iff.mp img.destination).1) agree present

theorem behavior (typed : Typing.WellTyped p name notes)
    (bound : Carriers img.inputs xs) (good : valid img.inputs xs)
    (canWrite : Writable img.adapter.result dst caller) (fuel : Nat) :
    Behavior img.adapter.result img.inputs.length dst caller m
      (exec p policy fuel (frame img.image.proc (arguments img.inputs xs)) [] m)
      (runExport img.text img.image.definition.text xs dst caller fuel unit.unit.definitions) := by
  obtain ⟨n,lo,hi,res⟩ := behavior_within (m := m) (policy := policy) .single img typed bound good canWrite fuel
  have e : n = fuel := by simp only [Vive.Compiler.Rendered.Groups.Mode.width] at hi; omega
  simpa only [e] using res

/-- An executable can append its entry function after the export.
    The additional text preserves every resolved call in the unit. -/
theorem extension (typed : Typing.WellTyped p name notes) (bound : Carriers img.inputs xs) :
    runExport img.text img.image.definition.text xs dst caller fuel (unit.unit.definitions ++ more) =
      runExport img.text img.image.definition.text xs dst caller fuel unit.unit.definitions := by
  let w := img.image.definition.worker
  have defined : Program.inUnit unit.unit.definitions w fuel (w.storage xs) ≠ .undefined := by
    intro bad
    have ok := (Renderer.Groups.unit_result (m := {}) (policy := {}) img.image typed
      (initialized img bound) (entered img bound) fuel).1
    rw [bad] at ok
    exact ok
  simp only [runExport,img.parsed,img.image.definition.parsed,Adapter.invoke,Adapter.start,if_pos img.called,
    preflight_correct img bound]
  cases valid img.inputs xs
  · rfl
  simp only [show Worker.resolveWith Parser.parseWorker = Worker.resolve from rfl]
  rw [Renderer.Groups.inUnit_append (more := more) defined]

end ViveProofs.Exports
