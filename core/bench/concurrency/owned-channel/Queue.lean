-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-! Linearization points of the capacity-one provider. The native mutex supplies serialization. -/
namespace OwnedChannel

structure World (α : Type) where
  sender : Bool
  receiver : Bool
  outgoing : List α
  pending : Option α
  incoming : List α

inductive Action where | send | receive | closeSender | closeReceiver

def step (q : World α) : Action → Bool × World α
  | .send => match q.sender, q.receiver, q.pending, q.outgoing with
    | true, true, none, x :: xs => (true, {q with pending := some x, outgoing := xs})
    | _, _, _, _ => (false, q)
  | .receive => match q.receiver, q.pending with
    | true, some x => (true, {q with pending := none, incoming := x :: q.incoming})
    | _, _ => (false, q)
  | .closeSender => (q.sender, {q with sender := false})
  | .closeReceiver => if q.pending.isSome then (false, q) else (q.receiver, {q with receiver := false})

def inventory (weight : α → Nat) (q : World α) :=
  (q.outgoing.map weight).sum + (q.pending.map weight).getD 0 + (q.incoming.map weight).sum

/-- Choosing an indicator for any individual handle counts that handle across all three owners. -/
theorem conserved (weight : α → Nat) (q : World α) (a : Action) :
    inventory weight (step q a).2 = inventory weight q := by
  obtain ⟨tx, rx, xs, pending, ys⟩ := q
  cases a <;> cases tx <;> cases rx <;> cases xs <;> cases pending <;>
    simp [step, inventory] <;> omega

theorem history (weight : α → Nat) (q : World α) (actions : List Action) :
    inventory weight (actions.foldl (fun w a => (step w a).2) q) = inventory weight q := by
  induction actions generalizing q with
  | nil => rfl
  | cons a rest ih => exact (ih (step q a).2).trans (conserved weight q a)

theorem resident_close (q : World α) (resident : q.pending = some x) :
    step q .closeReceiver = (false,q) := by simp [step, resident]

theorem closed_send (q : World α) (closed : q.receiver = false) :
    step q .send = (false,q) := by cases tx : q.sender <;> simp [step, tx, closed]

end OwnedChannel
