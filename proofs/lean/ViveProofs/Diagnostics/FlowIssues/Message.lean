-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow

/-! The exact location, label, operation and cause included in a flow diagnostic. -/
namespace ViveProofs.Diagnostics.FlowIssues
open Vive.Core

open Check.Flow

/-- The ordered checks which can reject a worklist visit. The
    window witness names the lender of the first conflicting input. -/
inductive Cause where
  | join (reason : String)
  | anchor (child : Nat) (name : String)
  | place (reason : String)
  | window (root : Nat) (name note : String)
  | transfer (reason : String)
  | preflight (reason : String)
  | result (ok : Bool) (reason : String)
  | propagated (reason : String)

def Cause.text (d : Proc) : Cause → String
  | .join e | .place e | .transfer e | .result _ e => e
  | .anchor _ name => s!"cannot end a named lender of live window '{name}'"
  | .window _ name note => s!"'{name}' has a live mutable window{note}"
  | .preflight e => "window preflight and call refusal: " ++ e
  | .propagated e => s!"{e} when '?' returns err from procedure '{d.sourceName}'"

def label (d : Proc) (pc : Nat) := (d.labels.find? (·.2 == pc)).map (·.1) |>.getD (toString pc)

def render (d : Proc) (pc : Nat) (text : String) :=
  let line := d.body[pc]!
  s!"{line.location}: {text} ({d.sourceName}/{label d pc}: {String.intercalate " " line.words})"

def display (d : Proc) (pc : Nat) (issue : Cause) := render d pc (issue.text d)

abbrev CheckedStep := Except Cause

def publish (d : Proc) (pc : Nat) (result : CheckedStep α) := result.mapError (display d pc)

theorem publish_bind (result : CheckedStep α) (next : α → CheckedStep β) :
    publish d pc (result >>= next) = publish d pc result >>= fun x => publish d pc (next x) := by cases result <;> rfl

@[simp] theorem publish_ok (value : α) : publish d pc (.ok value) = Except.ok value := rfl

@[simp] theorem publish_error (issue : Cause) : publish (α := α) d pc (.error issue) = .error (display d pc issue) := rfl

theorem failure_iff (d : Proc) (pc : Nat) (act : CheckedStep α) :
    publish d pc act = .error msg ↔ ∃ reason, act = .error reason ∧ msg = display d pc reason := by
  cases act <;> simp [eq_comm]

theorem annotated (d : Proc) (r : Result α) : d.atInstruction pc r = r.mapError (render d pc) := rfl

/-- Project a result to its success or unchanged error. -/
def status (act : Except ε α) := act.map (fun _ => ())

theorem status_iff (act : Except ε α) : status act = .error e ↔ act = .error e := by
  cases act <;> simp [status,Except.map]

end ViveProofs.Diagnostics.FlowIssues
