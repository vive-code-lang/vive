-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Queue
import Vive.Protocol

/-! The source library puts labels and payloads in the same capacity-one slot.
    Projecting a payload into the earlier protocol model keeps its own identity
    in the queue; only the projection is used for checking the next action. -/
namespace OwnedChannel.Choice
open Vive.Protocol

inductive Message (α : Type) where
  | left | right | data (owner : α)

def Message.wire (view : α → Value) : Message α → Packet
  | .left => .left
  | .right => .right
  | .data x => .data (view x)

structure Lane (α : Type) where
  tx : Vive.Protocol.Session
  rx : Vive.Protocol.Session
  queue : World (Message α)

def Lane.Aligned (s : Lane α) (view : α → Value) : Prop :=
  match s.queue.pending with
  | none => s.tx = dual s.rx
  | some m => Emit (dual s.rx) (m.wire view) s.tx

def opened (plan : Vive.Protocol.Session) (outgoing : List (Message α)) : Lane α :=
  ⟨plan, dual plan, ⟨true, true, outgoing, none, []⟩⟩

theorem opened_aligned (plan : Vive.Protocol.Session) (outgoing : List (Message α))
    (view : α → Value) : (opened plan outgoing).Aligned view := by
  simp [Lane.Aligned, opened]

theorem failed_step (q : World α) (a : Action) (failed : (step q a).1 = false) :
    (step q a).2 = q := by
  obtain ⟨tx, rx, xs, pending, ys⟩ := q
  cases a <;> cases tx <;> cases rx <;> cases xs <;> cases pending <;> simp_all [step]

inductive Move (view : α → Value) (s : Lane α) : Action → Lane α → Prop where
  | send (first : s.queue.outgoing = m :: rest) (accepted : (step s.queue .send).1 = true)
      (admitted : Emit s.tx (m.wire view) next) :
      Move view s .send {s with tx := next, queue := (step s.queue .send).2}
  | receive (accepted : (step s.queue .receive).1 = true) :
      Move view s .receive {s with rx := dual s.tx, queue := (step s.queue .receive).2}
  | refuse (failed : (step s.queue a).1 = false) :
      Move view s a {s with queue := (step s.queue a).2}
  | stopSender : Move view s .closeSender {s with queue := (step s.queue .closeSender).2}
  | stopReceiver : Move view s .closeReceiver {s with queue := (step s.queue .closeReceiver).2}

theorem Move.aligned (action : Move view s a next) (initial : s.Aligned view) : next.Aligned view := by
  obtain ⟨tx, rx, ⟨sender, receiver, xs, pending, ys⟩⟩ := s
  cases action with
  | send first accepted admitted =>
    cases sender <;> cases receiver <;> cases pending <;>
      simp_all [Lane.Aligned, step]
  | receive accepted =>
    cases receiver <;> cases pending <;> simp_all [Lane.Aligned, step]
  | refuse failed => simpa only [failed_step _ _ failed] using initial
  | stopSender => exact initial
  | stopReceiver => cases pending <;> simpa [Lane.Aligned, step] using initial

inductive History (view : α → Value) : Lane α → List Action → Lane α → Prop where
  | nil : History view s [] s
  | cons : Move view s a mid → History view mid rest final → History view s (a :: rest) final

variable {α : Type} {s initial final : Lane α} {view : α → Value}

theorem History.aligned (h : History view initial actions final) (start : initial.Aligned view) :
    final.Aligned view := by
  induction h with
  | nil => exact start
  | cons move _ ih => exact ih (move.aligned start)

theorem reachable (h : History view (opened plan outgoing) actions final) : final.Aligned view :=
  h.aligned (opened_aligned _ _ _)

private theorem Move.sender_keeps_receiver (move : Move view s a t) (sender : a = .send ∨ a = .closeSender) :
    t.rx = s.rx := by cases move <;> simp_all

private theorem History.sender_keeps_receiver (h : History view initial actions final)
    (sender : ∀ a ∈ actions, a = .send ∨ a = .closeSender) : final.rx = initial.rx := by
  induction h with
  | nil => rfl
  | cons move _ ih =>
    exact (ih (fun a ha => sender a (List.mem_cons_of_mem _ ha))).trans
      (move.sender_keeps_receiver (sender _ (List.mem_cons_self)))

/-- An offered receiver can only get a label; that label uniquely determines
    the continuation it can publish on this lane. -/
theorem offered (h : s.Aligned view) (offering : s.rx = .offer l r)
    (resident : s.queue.pending = some m) :
    (m = .left ∧ s.tx = dual l) ∨ (m = .right ∧ s.tx = dual r) := by
  simp only [Lane.Aligned, resident, offering, dual] at h
  generalize state : s.tx = continuation at h ⊢
  cases m with
  | left => cases h; exact Or.inl ⟨rfl, rfl⟩
  | right => cases h; exact Or.inr ⟨rfl, rfl⟩
  | data x => cases h

/-- A data receiver can never interpret either label as an owned descriptor. -/
theorem data_resident (h : s.Aligned view) (receiving : s.rx = .recv k tail)
    (resident : s.queue.pending = some m) :
    ∃ x, m = .data x ∧ (view x).kind = k ∧ s.tx = dual tail := by
  simp only [Lane.Aligned, resident, receiving, dual] at h
  generalize state : s.tx = continuation at h ⊢
  cases m with
  | left => cases h
  | right => cases h
  | data x => cases h; exact ⟨x, rfl, rfl, rfl⟩

/-- The receiver holds a sealed offer while its peer may publish another
    packet or close. Matching that offer still yields the originally selected
    continuation, including when the slot now holds a different label. -/
theorem delayed_match (h : s.Aligned view) (offering : s.rx = .offer l r)
    (resident : s.queue.pending = some m) (accepted : (step s.queue .receive).1 = true)
    (delay : History view {s with rx := dual s.tx, queue := (step s.queue .receive).2} actions final)
    (sender : ∀ a ∈ actions, a = .send ∨ a = .closeSender) :
    final.Aligned view ∧ ((m = .left ∧ final.rx = l) ∨ (m = .right ∧ final.rx = r)) := by
  refine ⟨delay.aligned ((Move.receive accepted).aligned h), ?_⟩
  have keeps : final.rx = dual s.tx := delay.sender_keeps_receiver sender
  rcases offered h offering resident with ⟨hm, hs⟩ | ⟨hm, hs⟩
  · exact Or.inl ⟨hm, by simpa [hs] using keeps⟩
  · exact Or.inr ⟨hm, by simpa [hs] using keeps⟩

def weight (count : α → Nat) : Message α → Nat
  | .left | .right => 0
  | .data x => count x

/-- Every queue action, including a refused send behind a resident label,
    preserves the number of occurrences of any selected resource. -/
theorem retained (q : World (Message α)) (count : α → Nat) (actions : List Action) :
    inventory (weight count) (actions.foldl (fun s a => (step s a).2) q) =
      inventory (weight count) q := history (weight count) q actions

end OwnedChannel.Choice

#print axioms OwnedChannel.Choice.reachable
#print axioms OwnedChannel.Choice.offered
#print axioms OwnedChannel.Choice.data_resident
#print axioms OwnedChannel.Choice.delayed_match
#print axioms OwnedChannel.Choice.retained
