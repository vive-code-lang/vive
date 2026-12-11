-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.Boundary
import Vive.Core.Reference.Library.Dialogue.Method
import Vive.Core.Reference.Library.Dialogue.Visible

/-! One pass of the task lane. It checks cancellation under the lock,
    releases before running the task, requests cancellation on error
    and fills the reserved position before revisiting the queue. -/
namespace Vive.Core.Reference.Library.TaskGroup.Lane

open Dialogue (Target Ports Cells Cell Replies Script itemAt wordAt)
structure Bindings where
  lock : Target
  check : Target
  claim : Target
  unlock : Target
  work : Target
  request : Target
  deriving Repr, DecidableEq

def lock : Replies := .uniform #[.vacant,.value,.value]
def check : Replies := .uniform #[.keep 0]
def claim : Replies := ⟨#[.value,.keep 1,.value,.word],#[.keep 0,.keep 1,.vacant,.vacant]⟩
def unlock : Replies := .uniform #[.vacant,.vacant,.value]
def work : Replies := ⟨#[.vacant,.value,.vacant],#[.vacant,.vacant,.value]⟩

def Bindings.ports (b : Bindings) : Ports := fun name =>
  if name = b.lock then some Lane.lock else if name = b.claim then some Lane.claim else
  if name = b.unlock then some Lane.unlock else if name = b.work then some Lane.work else
  if name = b.check ∨ name = b.request then some Lane.check else none

def inputs : Cells := #[itemAt 0 0,itemAt 0 1,itemAt 0 2]

def Bindings.stop (b : Bindings) (level : Nat) : Script :=
  let ret := Script.done true #[itemAt 0 2,itemAt (level+2) 1,itemAt (level+2) 2]
  .call b.unlock #[itemAt level 1,itemAt level 2,.vacant] Lane.unlock ret ret

def insert (level : Nat) (ok : Bool) : Cell :=
  .object (.tuple [.word (.lit (if ok then 0 else 1)),.atom (level,if ok then 1 else 2)])

def settleResult (level : Nat) (ok : Bool) : Script :=
  let view := itemAt (level+5) 1
  .done false #[itemAt (level+1) 2,view,itemAt (level+5) 2,view,wordAt (level+2) 3,insert level ok]

def Bindings.perform (b : Bindings) : Script :=
  let no := Script.call b.request #[itemAt 5 2] Lane.check (settleResult 1 false) (settleResult 1 false)
  .call b.work #[itemAt 1 2,.vacant,.vacant] Lane.work (settleResult 0 true) no

def Bindings.take (b : Bindings) : Script :=
  let run := Script.call b.unlock #[itemAt 2 1,itemAt 0 0,.vacant] Lane.unlock b.perform b.perform
  .call b.claim #[itemAt 1 2,itemAt 2 1,.vacant,.vacant] Lane.claim run (b.stop 2)

def Bindings.script (b : Bindings) : Script :=
  let run := Script.call b.check #[itemAt 1 2] Lane.check b.take (b.stop 1)
  .call b.lock #[itemAt 0 0,.vacant,.vacant] Lane.lock run run

def bindings? (p : Checked) (q : CheckedProc) : Option Bindings := do
  let calls := Dialogue.callees p q
  let find := calls.named?
  let lock ← find "shared_lock"
  let check ← find "cancel_check"
  let claim ← find "claim"
  let unlock ← find "shared_unlock"
  let request ← find "cancel_request"
  let work ← calls.first? fun _ dst => ![lock,check,claim,unlock,request].contains dst
  return ⟨lock,check,claim,unlock,work,request⟩

structure Certificate (p : Checked) (q : CheckedProc) where
  bindings : Bindings
  body : Dialogue.Summary p q inputs (finish p q)
  same : body.script = bindings.script

def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let b ← bindings? p q
  let pass ← Dialogue.summarizeTo? b.ports p q (boundary p q) inputs
  if same : pass.script = b.script then some ⟨b,pass,same⟩ else none

theorem Certificate.behaves (c : Certificate p q) (given : Dialogue.Supplied p oracle c.bindings.script e h) :
    Provider.Execution p e.policy oracle (Machine.frame q (e.slots inputs)) [] e.mem h stop mem k ↔
      Dialogue.Then (finish p q) p oracle c.bindings.script e h stop mem k := by
  rw [← c.same] at given ⊢
  exact c.body.follows given

end Vive.Core.Reference.Library.TaskGroup.Lane
