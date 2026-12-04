-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Public.Storage
import Vive.C.Objects.Group.Extents

namespace Vive.C.Objects.Public
open Machine (Bases)

/-- A rejected preflight returns false before invoking the worker.
    A refused worker keeps its edits to view storage and discards
    staged result locals. A successful worker publishes those locals
    to the actual result pointers, in the parsed order. -/
inductive Status where
  | pending (f : Machine.Frame)
  | returned (ok : Bool) (heap : Memory)
  | undefined

private def finish (w : Wrapper) (args : Arguments) (base : Bases) (status : Int) (slots : Machine.Slots) (m : Memory) :=
  if w.status.accepts status then
    match publish base args (fun i => slots[i]?.join) (destinations w.parameters) m with
    | none => Status.undefined
    | some bytes => .returned true bytes
  else .returned false m

def release (w : Wrapper) (args : Arguments) (base : Bases) : Machine.Status → Status
  | .undefined => .undefined
  | .running f => .pending f
  | .fault slots m => finish w args base (-1) slots m
  | .returned ok slots m => finish w args base (if ok then 1 else 0) slots m

abbrev Engine := TranslationUnit → String → Bases → Nat → Machine.Slots → Memory → Machine.Status

def invoke (w : Wrapper) (u : TranslationUnit) (args : Arguments) (base : Bases) (heap : Memory)
    (fuel : Nat) (helpers := Views.Helpers.specified) (engine : Engine := Group.run) :=
  if preflight w args base helpers then
    release w args base (engine u w.target base fuel (worker args) heap)
  else Status.returned false heap

def run (u : TranslationUnit) (name : String) (args : Arguments) (base : Bases) (heap : Memory)
    (fuel : Nat) (helpers := Views.Helpers.specified) (engine : Engine := Group.run) :=
  match wrapper u name with
  | none => Status.undefined
  | some w => invoke w u args base heap fuel helpers engine

theorem aborted (check : w.status = .one) : release w args base (.fault slots m) = .returned false m := by
  rw [release,finish,check]
  rfl

theorem release_congr {w : Wrapper} {s t : Machine.Slots}
    (same : ∀ d ∈ destinations w.parameters, s[d.1]?.join = t[d.1]?.join) :
    release w args base (.returned ok s m) = release w args base (.returned ok t m) := by
  simp only [release,finish,publish_congr (f := fun i => s[i]?.join) (g := fun i => t[i]?.join) same]

theorem refused : release w args base (.returned false slots m) = .returned false m := by
  rw [release,finish,Scalar.StatusTest.boolean]
  rfl

theorem released (done : publish base args (fun i => s[i]?.join) (destinations w.parameters) m = some bytes) :
    release w args base (.returned true s m) = .returned true bytes := by
  rw [release,finish,Scalar.StatusTest.boolean,if_pos rfl,done]

end Vive.C.Objects.Public
