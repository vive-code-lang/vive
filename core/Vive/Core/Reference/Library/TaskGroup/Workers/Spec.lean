-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Lane.Linked

/-! A launch splits the requested worker count into two parts.
    Both children use the same queue, token and arena. Refusal
    discharges the acquired handles and runs a single lane. -/
namespace Vive.Core.Reference.Library.TaskGroup.Workers

open Dialogue (Cell Cells Replies Script Target Scalar itemAt wordAt Condition)

structure Bindings where
  clone : Target
  shareToken : Target
  recurse : Target
  dropToken : Target
  release : Target
  lane : Target
  deriving Repr

def keep (n : Nat) := Replies.uniform (Array.ofFn fun i : Fin n => .keep i.val)
def same := keep 4
def single := keep 3
def retain := Replies.uniform #[.keep 0,.keep 0]
def release := Replies.uniform #[.vacant]

def viewAt (n : Nat) : Cell := .object (.ref (.atom (n,1)))
def handles (n : Nat) : Cells := #[itemAt n 0,viewAt n,itemAt n 2]
def args (n : Nat) (count : Cell) : Cells := #[itemAt n 0,viewAt n,itemAt n 2,count]
def inputs (n : Nat) := args n (wordAt n 3)
def copy (n i : Nat) : Cells := #[itemAt n i,.vacant]
def drop (n i : Nat) : Cells := #[itemAt n i]
def left (n : Nat) : Dialogue.Scalar := .shr (.slot (n,3)) (.lit 1)
def right (n : Nat) : Dialogue.Scalar := .sub (.slot (n,3)) (left n)

def complete (n : Nat) := Script.done true (inputs n)

def Bindings.fallback (b : Bindings) (n : Nat) : Script :=
  .call b.lane (handles n) single (complete (n+1)) (complete (n+1))

def Bindings.retire (b : Bindings) (n : Nat) (done_ : Script) : Script :=
  let share := Script.call b.release (drop (n+1) 0) Workers.release done_ done_
  .call b.dropToken (drop n 2) Workers.release share share

def Bindings.returned (b : Bindings) (n : Nat) (ok : Bool) : Script :=
  b.retire n (if ok then complete (n+2) else b.fallback (n+2))

def Bindings.launch (b : Bindings) : Script :=
  let second := fun ok =>
    let done_ := b.returned 4 ok
    Script.call b.recurse (args 3 (.word (.ref (right 3)))) same done_ done_
  let both := Script.call b.recurse (args 2 (.word (.ref (left 2)))) same (second true) (second false)
  .branch Dialogue.Plan.launch both (b.returned 2 false)

def multiple : Condition := ⟨.lt,.lit 1,.ref (.slot (0,3))⟩

def Bindings.script (b : Bindings) : Script :=
  let token := Script.call b.shareToken (copy 1 2) retain b.launch b.launch
  let two := Script.call b.clone (copy 0 0) retain token token
  .branch multiple two (b.fallback 0)

def bindings? (p : Checked) (q : CheckedProc) : Option Bindings := do
  let calls := Dialogue.callees p q
  let find := fun name => (calls.find? (·.1 == name)).map Prod.snd
  return ⟨← find "shared_clone", ← find "cancel_clone", .procedure q.decl.name,
          ← find "cancel_release", ← find "shared_release", ← find "task_lane"⟩

structure Certificate (p : Checked) (q : CheckedProc) where
  bindings : Bindings
  body : Dialogue.dialogue? bindings.script.ports p q (inputs 0) = some bindings.script
  local_ : q.decl.nativeLeaf = none
  identity : bindings.recurse = .procedure q.decl.name
  arity : q.decl.args.length = 4

def certify? (p : Checked) (q : CheckedProc) : Option (Certificate p q) := do
  let b ← bindings? p q
  if h : Dialogue.dialogue? b.script.ports p q (inputs 0) = some b.script ∧
      q.decl.nativeLeaf.isNone ∧ b.recurse = .procedure q.decl.name ∧ q.decl.args.length = 4 then
    some ⟨b,h.1,by simpa using h.2.1,h.2.2.1,h.2.2.2⟩
  else none

end Vive.Core.Reference.Library.TaskGroup.Workers
