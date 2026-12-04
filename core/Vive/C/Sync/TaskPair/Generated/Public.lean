-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Generated.Result
import Vive.C.Sync.Native.Export
import Vive.C.Sync.TaskPair.Observation

/-! The selected public wrapper masks cancellation, passes its argument to the checked task worker and publishes only its successful output. Every completed execution has a unique value and a journal parameterized by the number of clear polls. Every such journal occurs for a concrete sequence of worker selections. -/
namespace Vive.C.Sync.TaskPair.Generated

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Callback.Workers (Program Mode Return concrete)
open Native (TestHead LiveHead TestPair LivePair Branch Cursor Run Descriptor Holds)
open Atomic (Heap)
variable {p : Program} {x : Keys} {h : Heap}
open Native (published)

def target (u : TranslationUnit) (entry : String) := u.definitions.findSome? (Native.masked 1 entry)
structure Image (u : TranslationUnit) (entry sym : String) (c : Config) where
  wrapper : target u entry = some sym
  plan : Plan (program u) sym c

def checkImage (u : TranslationUnit) (entry sym : String) (c : Config) : Core.Result (Image u entry sym c) := do
  if wrapper : target u entry = some sym then return ⟨wrapper,←certify (program u) sym c⟩
  throw "expected a masked task caller with one staged word"

def invoke (u : TranslationUnit) (entry text : String) (old : Option UInt64)
    (arg : UInt64) (pick : Option UInt64) (go : Bool) (ss : List Side) (h : Heap) : Option (Run Native.Receipt) := do
  let sym ← target u entry
  let p := program u
  let out ← run p (bound p) text sym arg pick go ss h
  let cell ← Native.publish old {out.state with slots := out.state.slots.tail}
  return ⟨cell,out.history,out.heap⟩

private theorem publication : Native.publish old {(ending n v : Return UInt64 Descriptor) with slots := (ending n v : Return UInt64 Descriptor).slots.tail} = some (published old v) := by
  cases v <;> rfl

private theorem tag_eq (h : published old u = published old v) : u = v := by
  cases u <;> cases v <;> simp_all [published,Option.orElse]

def Returned (p : Program) (sym text : String) (arg : UInt64) (pick : Option UInt64) (h : Heap) (val : Option UInt64)
    (xs : List Scheduled.Note) (t : Heap) := ∃ go ss, run p (bound p) text sym arg pick go ss h = some (answer arg val xs t)

def Behavior (u : TranslationUnit) (entry text : String) (old : Option UInt64) (arg : UInt64) (pick : Option UInt64) (h : Heap)
    (val : Option UInt64) (xs : List Scheduled.Note) (t : Heap) :=
  ∃ go ss, invoke u entry text old arg pick go ss h = some ⟨published old val,xs,t⟩

theorem Plan.observations (pl : Plan p sym c) (lib : Atomic.Checked text) (free : Fresh h pick) :
    Returned p sym text arg pick h val xs t ↔ Observed c arg pick h val xs t := by
  constructor
  · rintro ⟨go,ss,run_⟩
    obtain ⟨i,eq⟩ := pl.returns lib (Nat.le_refl _) free run_
    obtain ⟨result_,log_,heap⟩ := Run.mk.inj eq
    have same := congrArg (fun v => Native.publish none {v with slots := v.slots.tail}) result_
    simp only [publication] at same
    exact ⟨⟨go,tag_eq (Option.some.inj same),i,log_⟩,heap⟩
  · rintro ⟨⟨go,rfl,i,rfl⟩,rfl⟩
    exact ⟨go,_,pl.realizes lib (Nat.le_refl _) free arg go i⟩

variable {go : Bool} {selection : Nat → Side}
variable (img : Image u entry sym c) (lib : Atomic.Checked text) (free : Fresh h pick)
include img

theorem Image.publishes (exec : run (program u) (bound (program u)) text sym arg pick go ss h = some (answer arg val xs t)) :
    invoke u entry text old arg pick go ss h = some ⟨published old val,xs,t⟩ := by
  simp [invoke,img.wrapper,exec,answer,publication]

include lib free

theorem Image.returns (exec : invoke u entry text old arg pick go ss h = some out) :
    ∃ i, out = ⟨published old (c.answer arg pick go),history arg pick go i,h⟩ := by
  unfold invoke at exec
  rw [img.wrapper] at exec
  dsimp only [bind,Option.bind] at exec
  cases done_ : run (program u) (bound (program u)) text sym arg pick go ss h with
  | none => simp [done_] at exec
  | some result_ =>
    obtain ⟨i,rfl⟩ := img.plan.returns lib (Nat.le_refl _) free done_
    exact ⟨i,by simpa [done_,answer,publication] using exec.symm⟩

theorem Image.behaviors : Behavior u entry text old arg pick h val xs t ↔ Observed c arg pick h val xs t := by
  constructor
  · rintro ⟨go,ss,ret⟩
    obtain ⟨i,out⟩ := img.returns lib free ret
    obtain ⟨same,log_,heap⟩ := Run.mk.inj out
    exact ⟨⟨go,tag_eq same,i,log_⟩,heap⟩
  · intro obs
    obtain ⟨go,ss,run_⟩ := (img.plan.observations lib free).mpr obs
    exact ⟨go,ss,img.publishes run_⟩

theorem Image.fair (order : Joined.Fair selection) :
    ∃ len i, invoke u entry text old arg pick go (Joined.selection selection 0 len) h =
      some ⟨published old (c.answer arg pick go),history arg pick go i,h⟩ := by
  obtain ⟨len,i,got⟩ := img.plan.fair lib (Nat.le_refl _) free order
  exact ⟨len,i,img.publishes got⟩

end Vive.C.Sync.TaskPair.Generated
