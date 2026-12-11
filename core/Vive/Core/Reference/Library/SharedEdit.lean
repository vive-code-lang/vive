-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Method
import Vive.Core.Reference.Library.Dialogue.Visible

/-! The selected shared_with wrapper locks, invokes its editing
    callback, and unlocks on both callback exits. The payload and
    context after refusal are the values returned by the callback. -/
namespace Vive.Core.Reference.Library.SharedEdit

open Dialogue

structure Bindings where
  lock : Target
  edit : Target
  unlock : Target
  deriving DecidableEq, Repr

def lock : Replies := .uniform #[.vacant,.value,.value]
def edit : Replies := .uniform #[.value,.value]
def unlock : Replies := .uniform #[.vacant,.vacant,.value]

def Bindings.ports (b : Bindings) : Ports := fun target =>
  if target = b.lock then some SharedEdit.lock
  else if target = b.edit then some SharedEdit.edit
  else if target = b.unlock then some SharedEdit.unlock else none

def inputs : Cells := #[itemAt 0 0,itemAt 0 1]

def Bindings.finish (b : Bindings) (ok : Bool) : Script :=
  let returned := Script.done ok #[itemAt 0 2,itemAt 1 0]
  .call b.unlock #[itemAt 1 1,itemAt 0 1,.vacant] SharedEdit.unlock returned returned

def Bindings.script (b : Bindings) : Script :=
  let update := Script.call b.edit #[itemAt 1 1,itemAt 0 2] SharedEdit.edit (b.finish true) (b.finish false)
  .call b.lock #[itemAt 0 0,.vacant,.vacant] SharedEdit.lock update update

def checked (p : Checked) (q : CheckedProc) (b : Bindings) : Bool :=
  decide (dialogue? b.ports p q inputs = some b.script)

theorem implements {b : Bindings} (ok : checked p q b) : Implements p q inputs b.script :=
  dialogue_sound (of_decide_eq_true ok)

def bindings? (p : Checked) (q : CheckedProc) : Option {b : Bindings // checked p q b} := do
  let calls := callees p q
  let (_,lock) ← calls.find? (·.1 == "shared_lock")
  let (_,unlock) ← calls.find? (·.1 == "shared_unlock")
  let (_,edit) ← calls.find? (fun x => decide (x.2 ≠ lock ∧ x.2 ≠ unlock))
  let b := {lock,edit,unlock}
  if h : checked p q b then some ⟨b,h⟩ else none

inductive Lifecycle (b : Bindings) (share context : Value) : List Exchange → Machine.Stop → Prop
  | cycle {locked edits released : Slots}
      (guarded : locked[1]! = some guard_) (payload : locked[2]! = some before)
      (changed : edits[1]! = some after) (update : edits[0]! = some ctx)
      (restored : released[2]! = some handle) :
      Lifecycle b share context
        [⟨b.lock,#[some share,none,none],acquired,locked⟩,
         ⟨b.edit,#[some context,some before],ok,edits⟩,
         ⟨b.unlock,#[some guard_,some after,none],unlocked,released⟩]
        (.returned ok #[some handle,some ctx])

abbrev source (share context : Value) (m : Memory) (policy : RunPolicy) :=
  Env.initial #[some share,some context] m policy

private def valueAt (slots : Slots) (i : Nat) := slots[i]!.getD (.word 0)

private theorem present {slots : Slots} (h : ∃ v, slots[i]! = some v) :
    slots[i]! = some (valueAt slots i) := by obtain ⟨_,eq⟩ := h; simp [valueAt,eq]

private theorem completes {b : Bindings}
    (t : Trace p oracle b.script (source share ctx m policy) host xs stop mem last) :
    Lifecycle b share ctx xs stop := by
  obtain ⟨accepted,locked,_,_,_,rfl,valid,next⟩ := t.exchange
  simp only [ite_self] at next
  obtain ⟨ok,edits,_,_,_,rfl,changed,next⟩ := next.exchange
  have cond : (if ok then b.finish true else b.finish false) = b.finish ok := by cases ok <;> rfl
  rw [cond] at next
  obtain ⟨unlocked,returned,_,_,_,rfl,done_,next⟩ := next.exchange
  simp only [ite_self] at next
  obtain ⟨rfl,rfl⟩ := next.finished
  simp only [lock,edit,unlock,Replies.on_uniform] at valid changed done_
  exact .cycle (present (valid 1 (by decide))) (present (valid 2 (by decide)))
    (present (changed 1 (by decide))) (present (changed 0 (by decide))) (present (done_ 2 (by decide)))

theorem shared_with {b : Bindings} (cert : checked p q b)
    (replies : Supplied p oracle b.script (source share context m policy) host)
    (run : Provider.Execution p policy oracle (Machine.frame q #[some share,some context]) [] m host stop mem last) :
    ∃ xs, Trace p oracle b.script (source share context m policy) host xs (visible q.decl.args.length stop) mem last ∧
      Lifecycle b share context xs (visible q.decl.args.length stop) := by
  obtain ⟨xs,t⟩ := ((implements cert) replies).mp ⟨stop,run,rfl⟩
  exact ⟨xs,t,completes t⟩

end Vive.Core.Reference.Library.SharedEdit
