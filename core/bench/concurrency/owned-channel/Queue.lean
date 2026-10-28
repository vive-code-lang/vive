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

namespace OwnedChannel

/-- Tags are proof data. Forgetting them commutes with every provider step. -/
def World.map (f : α → β) (q : World α) : World β :=
  ⟨q.sender, q.receiver, q.outgoing.map f, q.pending.map f, q.incoming.map f⟩

theorem map_step (f : α → β) (q : World α) (a : Action) :
    step (q.map f) a = ((step q a).1, (step q a).2.map f) := by
  obtain ⟨tx, rx, xs, pending, ys⟩ := q
  cases a <;> cases tx <;> cases rx <;> cases xs <;> cases pending <;> rfl

/-- A phase includes both the declared tag and the payload type. The provider
    stores the descriptor; the phase on a packet exists only in this model. -/
structure Session (phase payload : Type) where
  queue : World (phase × payload)
  tx : List phase
  rx : List phase

def Session.Aligned (s : Session phase payload) : Prop :=
  match s.queue.pending with
  | none => s.rx = s.tx
  | some packet => s.rx = packet.1 :: s.tx

/-- The sending method's formal message type is its current phase. Receiving
    requires a nonterminal endpoint but does not inspect a tag on the descriptor. -/
def Session.Admitted (s : Session phase payload) : Action → Prop
  | .send => ∀ packet rest, s.queue.outgoing = packet :: rest → s.tx.head? = some packet.1
  | .receive => s.rx ≠ []
  | .closeSender | .closeReceiver => True

def Session.advance (s : Session phase payload) (action : Action) : Session phase payload :=
  let (ok, queue) := step s.queue action
  match action with
  | .send => {s with queue, tx := if ok then s.tx.drop 1 else s.tx}
  | .receive => {s with queue, rx := if ok then s.rx.drop 1 else s.rx}
  | .closeSender | .closeReceiver => {s with queue}

theorem Session.aligned_advance (s : Session phase payload) (action : Action)
    (aligned : s.Aligned) (admitted : s.Admitted action) : (s.advance action).Aligned := by
  obtain ⟨⟨sender, receiver, outgoing, pending, incoming⟩, tx, rx⟩ := s
  cases action <;> cases sender <;> cases receiver <;> cases outgoing <;> cases pending <;>
    cases tx <;> simp_all [Session.Aligned, Session.Admitted, Session.advance, step]

/-- A successful tag-free receive publishes exactly the head packet and its
    ghost phase is exactly the receiver's current static phase. -/
theorem Session.receive_expected (s : Session phase payload) (aligned : s.Aligned)
    (accepted : (step s.queue .receive).1 = true) :
    ∃ packet, s.queue.pending = some packet ∧ s.rx.head? = some packet.1 ∧
      (step s.queue .receive).2.incoming = packet :: s.queue.incoming := by
  obtain ⟨⟨sender, receiver, outgoing, pending, incoming⟩, tx, rx⟩ := s
  cases receiver <;> cases pending <;> simp_all [Session.Aligned, step]

inductive Session.History : Session phase payload → List Action → Session phase payload → Prop where
  | nil : History s [] s
  | cons : s.Admitted a → History (s.advance a) rest final → History s (a :: rest) final

theorem Session.aligned_history {initial final : Session phase payload} {actions : List Action}
    (history : Session.History initial actions final) (aligned : initial.Aligned) : final.Aligned := by
  induction history with
  | nil => exact aligned
  | cons admitted _ ih => exact ih (Session.aligned_advance _ _ aligned admitted)

end OwnedChannel

#print axioms OwnedChannel.map_step
#print axioms OwnedChannel.Session.aligned_advance
#print axioms OwnedChannel.Session.receive_expected
#print axioms OwnedChannel.Session.aligned_history
