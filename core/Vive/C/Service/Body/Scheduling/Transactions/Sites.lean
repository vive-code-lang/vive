-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Transaction.Bridge
import Vive.C.Service.Body.Scheduling.Statements
import Vive.C.Service.Body.Scheduling.Selectors
import Vive.C.Service.Body.Scheduling.Globals

/-!
# Transactions touched by the selected native statement

A mark holds the two raw globals and the arm selected in each
parallel ancestor. A sequential fallback has no opposing pthread.
The scope identity includes the parent's symbol and call label,
and both emitted worker symbols.
-/
namespace Vive.C.Service.Body.Scheduling.Transactions

open Vive.Runtime.Service (RunOptions)

abbrev Command := Runtime.Transaction.Call
abbrev Snapshot := Runtime.Transaction.State

def view (w : World) := Runtime.Transaction.snapshot w.libraries

theorem start {defs : Definitions} (ran : defs.start input = some a) : view a.world = {} :=
  congrArg (fun g : Globals => Runtime.Transaction.snapshot g.libs) (Globals.entry ran)

def action : Statement → Option Command
  | .inl (.commit accepted) => some (.finish accepted)
  | .inr (.test req ..) => Runtime.Transaction.ofRequest req
  | _ => none

structure Site where
  parent : String
  label : String
  left : String
  right : String
  deriving DecidableEq

def atSite (s : Scope) : Site :=
  ⟨s.parent.frame.fn.symbol,s.parent.frame.next,s.site.left.call.symbol,s.site.right.call.symbol⟩

def ancestors : Task → Path → List (Site × Bool)
  | .joined s l r, side::rest =>
    let deeper := ancestors (if side then r else l) rest
    if s.parallel then (atSite s,side)::deeper else deeper
  | _,_ => []

structure Mark where
  op : Option Command
  before : Snapshot
  arms : List (Site × Bool)

def locate (s : State) (lane : Path) : Mark :=
  ⟨(statement (s.1.locate lane)).bind action,view s.2,ancestors s.1 lane⟩

def mark (s : State) (tick : Nat) : Mark := locate s (s.1.route tick)

def Mark.touches (e : Mark) := e.op.any Runtime.Transaction.Call.touches

def Mark.delivered (e : Mark) (cfg : RunOptions) := e.op == some .submit && cfg.deliver

def Mark.receipt (e : Mark) : Option String :=
  match e.op with
  | some (.finish b) => some (if b then "finish" else "abort")
  | _ => none

def Mark.after (e : Mark) (cfg : RunOptions) : Snapshot :=
  {applied := if e.delivered cfg then e.before.applied+1 else e.before.applied,
   receipt := e.receipt.orElse fun _ => e.before.receipt}

theorem Mark.raw {e : Mark} (method : e.op = some cmd) :
    ((Runtime.Transaction.Kernel.standard mode).invoke cfg e.before cmd).2 = e.after cfg := by
  cases cmd <;> simp [after,delivered,receipt,method,Runtime.Transaction.Kernel.invoke,
    Runtime.Transaction.Kernel.standard,Runtime.Transaction.Input.read]
  all_goals first | rfl | (by_cases ok : cfg.deliver <;> simp only [ok,if_pos,if_neg] <;> rfl)

end Vive.C.Service.Body.Scheduling.Transactions
