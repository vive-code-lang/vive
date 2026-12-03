-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Workers.Agreement
import Vive.Core.Reference.Library.TaskGroup.Recovery.Journal
import Vive.Core.Reference.Library.SharedCell.Creation.Balance

/-! The public task-group dialogue. It allocates either an empty
    indexed result or a queue and a destination arena. Both paths
    through the shared queue end with recovery of its unstarted jobs. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Dialogue (Target Replies Script Cells Cell Scalar Condition itemAt wordAt primitive)

structure Bindings where
  query : Target
  create : Target
  workers : Target
  recover : Target

def queried := Replies.uniform #[.keep 0,.word]
def created : Replies := ⟨#[.vacant,.value,.value],#[.keep 0,.vacant,.vacant]⟩
def recovered := Replies.uniform #[.vacant,.vacant,.value]

def output (n : Nat) (jobs result : Cell) : Cells := #[itemAt n 0,jobs,wordAt n 2,result]
def inputs (n : Nat) := output n (itemAt n 1) .vacant
def refused (n : Nat) := Script.done false (inputs n)

def delivered (n : Nat) (ok : Bool) : Cells :=
  output (n+4) (itemAt 0 2) (if ok then itemAt 1 0 else .vacant)

def Bindings.reclaim (b : Bindings) (n : Nat) (ok : Bool) : Script :=
  let complete := Script.done ok (delivered n ok)
  .call b.recover #[itemAt n 1,itemAt n 2,.vacant] recovered complete complete

def workerCount : Cell :=
  let n := Dialogue.Scalar.slot (3,0)
  let workers := Dialogue.Scalar.slot (4,2)
  .word (.ref (.select .lt n workers n workers))

def workerArgs : Cells := #[itemAt 1 2,.object (.ref (.atom (0,0))),itemAt 4 0,workerCount]

def Bindings.dispatch (b : Bindings) : Script :=
  let collect := b.reclaim 3 true
  let finish_ := primitive .finish #[itemAt 1 0] collect collect
  .call b.workers workerArgs Workers.same finish_ finish_

def createArgs : Cells := #[itemAt 2 1,.vacant,.vacant]
def queryArgs : Cells := #[itemAt 1 0,.vacant]

def Bindings.start (b : Bindings) : Script :=
  let prepare := primitive .prepare #[wordAt 2 0] b.dispatch (b.reclaim 1 false)
  .call b.create createArgs created prepare (refused 3)

def empty : Script :=
  let done_ := Script.done true (output 3 (itemAt 3 1) (itemAt 0 0))
  primitive .initialize #[wordAt 1 0] done_ (refused 3)

def enabled : Condition := ⟨.lt,.lit 0,.ref (.slot (0,2))⟩
def clear : Condition := ⟨.eq,.ref (.slot (0,1)),.lit 0⟩
def zero : Condition := ⟨.eq,.ref (.slot (1,0)),.lit 0⟩

def Bindings.checked (b : Bindings) : Script :=
  .branch clear (.branch zero empty b.start) empty

def Bindings.script (b : Bindings) : Script :=
  let query := Script.call b.query queryArgs queried b.checked b.checked
  .branch enabled (primitive .length #[itemAt 0 1] query query) (refused 0)

def bindings? (p : Checked) (q : CheckedProc) : Option Bindings := do
  let calls := Dialogue.callees p q
  let find := fun name => (calls.find? (·.1 == name)).map Prod.snd
  return ⟨←find "cancel_requested",←find "shared_new",←find "task_workers",←find "recover_jobs"⟩

structure Certificate (p : Checked) (q : CheckedProc) where
  bindings : Bindings
  body : Dialogue.dialogue? bindings.script.ports p q (inputs 0) = some bindings.script
  arity : q.decl.args.length = 4

def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let b ← bindings? p q
  if h : Dialogue.dialogue? b.script.ports p q (inputs 0) = some b.script ∧ q.decl.args.length = 4 then
    some ⟨b,h.1,h.2⟩
  else none

end Vive.Core.Reference.Library.TaskGroup.Group
