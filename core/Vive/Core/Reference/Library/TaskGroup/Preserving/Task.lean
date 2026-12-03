-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.WordRecord
import Vive.Core.Reference.Library.Adapter.Landing
import Vive.Core.Reference.Library.Adapter.Structure

/-! The callback returns its input record on every job. A
    selected word routes the record to the failure exit,
    and every other word routes it to the success exit. -/
namespace Vive.Core.Reference.Library.TaskGroup.Preserving

open Adapter (Completion Reader Comparison)
open Lane (workArgs worked)

def job (v : UInt64) := Value.record [.word v]
def status (bad val : UInt64) := val != bad
abbrev Cells := Adapter.Structured Unit Empty
def arg : Adapter.Symbol Unit (Adapter.Payload Unit Empty) := .object (.tuple [.word (.ref ())])
def input : Cells := #[arg,.vacant,.vacant]
def output : Bool → Cells | true => #[.vacant,arg,.vacant] | false => #[.vacant,.vacant,arg]

structure Case (bad : UInt64) (ok : Bool) where
  val : UInt64
  branch : status bad val = ok
  mem : Memory
  policy : RunPolicy

def state (s : Case bad ok) : Adapter.Env Unit Empty := ⟨fun _ => s.val,Empty.elim,s.policy,fun _ => s.mem,0,#[]⟩
abbrev env (s : Case bad ok) := (state s).structured

private def reader (bad : UInt64) (ok : Bool) (p : Checked) : Reader (env (bad := bad) (ok := ok)) p where
  compare := fun cmp a b => if h : cmp = .eq ∧ a = .ref () ∧ b = .lit bad then
    some ⟨!ok,fun x => by
      rw [h.1,h.2.1,h.2.2]
      change (x.val == bad) = !ok
      simpa only [status,bne,Bool.not_not] using congrArg Bool.not x.branch⟩ else none
  primitive := Adapter.structured? state

abbrev Path (bad : UInt64) (ok : Bool) (p : Checked) (q : CheckedProc) :=
  Completion (env (bad := bad) (ok := ok)) p (Adapter.entry env q input) 0 ok (output ok) 0

private def path? (bad : UInt64) (ok : Bool) (p : Checked) (q : CheckedProc) : Option (Path bad ok p q) := do
  (← (reader bad ok p).summarize? q input 0).finish? ok (output ok)

structure Plan (p : Checked) (q : CheckedProc) where
  bad : UInt64
  path : (ok : Bool) → Path bad ok p q

def select? (p : Checked) (q : CheckedProc) : Option (Plan p q) := do
  for ins in q.code do
    if let .step (.cmp .eq _ (.lit value)) .. := ins then
      if let some a := path? value true p q then
        if let some b := path? value false p q then return ⟨value,fun | true => a | false => b⟩
  none

def Plan.cost (s : Plan p q) (v : UInt64) := (s.path (status s.bad v)).cost.fixed

theorem Plan.returns (s : Plan p q) (v : UInt64) :
    Returns p policy (s.cost v) (Machine.frame q (workArgs (job v))) m
      (status s.bad v) (worked (status s.bad v) (job v)) m := by
  let ok := status s.bad v
  let d : Case s.bad ok := ⟨v,rfl,m,policy⟩
  have eq (tag) : (env d).slots (output tag) = worked tag (job v) := by cases tag <;> rfl
  have exec := (s.path ok).runs d
  rw [eq] at exec
  exact exec

end Vive.Core.Reference.Library.TaskGroup.Preserving
