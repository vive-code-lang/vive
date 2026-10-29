-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Queue

/-! Settling an incoming drain ticket after its remote sender has stopped. -/
namespace OwnedChannel.Session

/-- The client learns whether a packet is resident by attempting to close its ticket. -/
def drainActions (s : Session phase payload) : List Action :=
  if (step s.queue .closeReceiver).1 then [.closeReceiver]
  else [.closeReceiver, .receive, .closeReceiver]

private def outcomes (s : Session phase payload) : List Action → List Bool
  | [] => []
  | a :: rest => (step s.queue a).1 :: outcomes (s.advance a) rest

def drainOutcomes (s : Session phase payload) := outcomes s (drainActions s)

def settled (s : Session phase payload) := (drainActions s).foldl Session.advance s

/-- Closing the sender preserves the queued packet and all unsent packets. It does not
    consume the receiving peer's phase or the data that peer already received. -/
theorem stop_sender (s : Session phase payload) (live : s.queue.sender = true) :
    (step s.queue .closeSender).1 = true ∧
    s.advance .closeSender = {s with queue := {s.queue with sender := false}} := by
  exact ⟨live, rfl⟩

/-- A refused receiver close returns its full original phase and queue. -/
theorem refuse_resident_close (s : Session phase payload) (resident : s.queue.pending = some packet) :
    (step s.queue .closeReceiver).1 = false ∧ s.advance .closeReceiver = s := by
  have failed := resident_close s.queue resident
  simp [Session.advance, failed]

/-- An empty ticket closes at once. Otherwise the trace is one refusal, one successful
    receive and one successful close. A resident requires the existing receiving phase. -/
theorem drain_after_stop (s : Session phase payload) (stopped : s.queue.sender = false)
    (openReceiver : s.queue.receiver = true) (aligned : s.Aligned) :
    s.History (drainActions s) (settled s) ∧
    drainOutcomes s = (if s.queue.pending.isSome then [false, true, true] else [true]) ∧
    (settled s).queue = { s.queue with
      receiver := false
      pending := none
      incoming := s.queue.pending.toList ++ s.queue.incoming } ∧
    (settled s).tx = s.tx ∧
    (settled s).rx = (if s.queue.pending.isSome then s.rx.drop 1 else s.rx) := by
  obtain ⟨⟨sender, receiver, outgoing, pending, incoming⟩, tx, rx⟩ := s
  change sender = false at stopped
  change receiver = true at openReceiver
  subst sender
  subst receiver
  cases pending with
  | none => exact ⟨.cons trivial .nil, rfl, rfl, rfl, rfl⟩
  | some packet =>
    change rx = packet.1 :: tx at aligned
    subst rx
    refine ⟨.cons trivial (.cons ?_ (.cons trivial .nil)), rfl, rfl, rfl, rfl⟩
    simp [Admitted, advance, step]

/-- The drain trace does not lose or duplicate a resource, for any observation of its weight. -/
theorem drain_inventory (s : Session phase payload) (weight : phase × payload → Nat) :
    inventory weight (settled s).queue = inventory weight s.queue := by
  have general (current : Session phase payload) (actions : List Action) :
      inventory weight (actions.foldl Session.advance current).queue = inventory weight current.queue := by
    induction actions generalizing current with
    | nil => rfl
    | cons a rest ih =>
      have eq : (current.advance a).queue = (step current.queue a).2 := by
        cases a <;> rfl
      calc
        _ = inventory weight (current.advance a).queue := ih (current.advance a)
        _ = inventory weight current.queue := by rw [eq]; exact conserved weight current.queue a
  exact general s (drainActions s)

#print axioms stop_sender
#print axioms refuse_resident_close
#print axioms drain_after_stop
#print axioms drain_inventory
end OwnedChannel.Session
