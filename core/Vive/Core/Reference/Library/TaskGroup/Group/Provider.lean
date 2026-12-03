-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.State

/-! The raw provider invariants at a group boundary. Creation
    installs one initial share at a fresh identity. Token and
    queue operations use separate host stores. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Provider (Oracle)
open SharedCell.Creation (accept reject sent symbol)
open Cancellation (packed)
open Lane (ReturnsAs)

structure Supply (l : Linked source p q) (x : Input) (oracle : Oracle σ) (load : σ → Store) : Prop where
  ports : ∀ id, Ports p oracle load id l.element
  create : SharedCell.Creation.Contract l.creator oracle (fun h => (load h).bank) x.buffer
  accepted : ∀ m h id mem k, oracle (.external symbol) (sent x.buffer) m h (accept id mem) k →
    (load h).shares id = 0 ∧ (load k).shares = writeCount (load h).shares id 1 ∧ (load k).tokens = (load h).tokens
  refused : ∀ m h mem k, oracle (.external symbol) (sent x.buffer) m h (reject x.buffer mem) k →
    (load k).shares = (load h).shares ∧ (load k).tokens = (load h).tokens

def Fresh (base : Store) (id : UInt64) := base.bank id = .closed ∧ base.shares id = 0

def bits (flag : Bool) : UInt64 := if flag then 1 else 0
def checkedArgs (x : Input) (flag : Bool) : Slots := #[packed x.token,word (bits flag)]

variable {x : Input} {oracle : Oracle σ} {load : σ → Store} {l : Linked source p q}

theorem live.kept (h : live x base clones flag) : signaled x base clones flag = base := by
  apply Store.ext <;> try rfl
  funext i
  by_cases eq : i = x.token
  · subst i; simpa [signaled,Cancellation.put] using h.symm
  · simp [signaled,Cancellation.put,eq]

theorem Fresh.restore (old : Fresh base key_) :
    (x.scope base clones ty key_).state .closed flag = signaled x base clones flag := by
  apply Store.ext <;> try rfl
  · funext i
    by_cases eq : key_ = i
    · subst i; simpa [Scope.state,Input.scope,signaled,Provider.Shared.install] using old.1.symm
    · simp [Scope.state,Input.scope,signaled,Provider.Shared.install,eq]
  · funext i
    by_cases eq : key_ = i
    · subst i; simpa [Scope.state,Input.scope,signaled,writeCount] using old.2.symm
    · simp [Scope.state,Input.scope,signaled,writeCount,eq]

private theorem loaded {before : Store} (initial : live x before clones flag)
    (response : Cancellation.Response x.token .requested event seen)
    (move : Cancellation.Change before.tokens event final) :
    seen = .returned true (checkedArgs x flag) ∧ final = before.tokens := by
  cases response
  cases move with
  | load found =>
    cases Option.some.inj (initial.symm.trans found)
    exact ⟨rfl,rfl⟩

theorem Supply.queried (ports : Supply l x oracle load) (initial : live x (load h) clones flag)
    (run : l.bindings.query.invoke p policy oracle (raw (packed x.token)) m h stop mem k) :
    ReturnsAs stop true (checkedArgs x flag) ∧ mem = m ∧ load k = load h := by
  obtain ⟨_,resp,change_,bank,shares,mem⟩ := l.query.effect (id_ := x.token) (ports.ports 0) run
  obtain ⟨seen,tokens⟩ := loaded initial resp change_
  exact ⟨SharedCell.reveal seen,mem,Store.ext bank shares tokens⟩

end Vive.Core.Reference.Library.TaskGroup.Group
