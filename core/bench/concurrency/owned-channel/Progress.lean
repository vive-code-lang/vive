-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Queue

/-! Progress of one finite session on the source library’s capacity-one provider model. -/
namespace OwnedChannel

/-- Read the single FIFO in delivery order, including messages still held by the producer. -/
def World.deliveryOrder (q : World α) : List α :=
  q.incoming.reverse ++ q.pending.toList ++ q.outgoing

theorem World.deliveryOrder_step (q : World α) (a : Action) :
    ((step q a).2).deliveryOrder = q.deliveryOrder := by
  obtain ⟨tx, rx, xs, pending, ys⟩ := q
  cases a <;> cases tx <;> cases rx <;> cases xs <;> cases pending <;>
    simp [World.deliveryOrder, step, List.append_assoc]

/-- Both ends remain open, and the producer already holds one correctly typed packet for
    every remaining send. A consumer running the receive method can always drain its slot. -/
def Session.Prepared (s : Session phase payload) : Prop :=
  s.queue.sender = true ∧ s.queue.receiver = true ∧
    s.queue.outgoing.map Prod.fst = s.tx ∧ s.Aligned

/-- A transfer in this trace has really succeeded at the provider. -/
def Session.Transfers (s : Session phase payload) (a : Action) : Prop :=
  (a = .send ∨ a = .receive) ∧ s.Admitted a ∧ (step s.queue a).1 = true

/-- At least one transfer is enabled whenever the receiver still has a phase. Each enabled
    choice here consumes one of the remaining send or receive phases. -/
theorem Session.next_transfer (s : Session phase payload) (ready : s.Prepared) (unfinished : s.rx ≠ []) :
    ∃ a, s.Transfers a ∧ (s.advance a).Prepared ∧
      (s.advance a).tx.length + (s.advance a).rx.length + 1 = s.tx.length + s.rx.length := by
  obtain ⟨⟨txOpen, rxOpen, outgoing, pending, incoming⟩, tx, rx⟩ := s
  obtain ⟨hTx, hRx, packets, aligned⟩ := ready
  change txOpen = true at hTx
  change rxOpen = true at hRx
  change outgoing.map Prod.fst = tx at packets
  subst txOpen; subst rxOpen; subst tx
  cases pending with
  | none =>
    change rx = outgoing.map Prod.fst at aligned
    subst rx
    cases outgoing with
    | nil => exact (unfinished rfl).elim
    | cons packet rest =>
      refine ⟨.send, ?_⟩
      simp [Session.Transfers, Session.Prepared, Session.Admitted, Session.Aligned, Session.advance, step]
      <;> omega
  | some packet =>
    change rx = packet.1 :: outgoing.map Prod.fst at aligned
    subst rx
    refine ⟨.receive, ?_⟩
    simp [Session.Transfers, Session.Prepared, Session.Admitted, Session.Aligned, Session.advance, step]
    <;> omega

/-- A one-slot queue cannot admit a send and receive in the same state. Thus every
    scheduler selecting an enabled transfer must select the same operation. -/
theorem Session.unique_transfer (s : Session phase payload) (left : s.Transfers a) (right : s.Transfers b) :
    a = b := by
  obtain ⟨⟨tx, rx, outgoing, pending, incoming⟩, _, _⟩ := s
  obtain ⟨aForm, _, aOk⟩ := left
  obtain ⟨bForm, _, bOk⟩ := right
  rcases aForm with rfl | rfl <;> rcases bForm with rfl | rfl <;> first | rfl | skip
  all_goals cases tx <;> cases rx <;> cases pending <;> cases outgoing <;> simp_all [step]

/-- A finite trace consisting entirely of successful operations on the source session. -/
inductive Session.TransferRun : Session phase payload → List Action → Session phase payload → Prop where
  | nil : TransferRun s [] s
  | cons : s.Transfers a → TransferRun (s.advance a) rest final → TransferRun s (a :: rest) final

theorem Session.TransferRun.history {s final : Session phase payload} {actions : List Action}
    (run : TransferRun s actions final) : Session.History s actions final := by
  induction run with
  | nil => exact .nil
  | cons accepted _ ih => exact .cons accepted.2.1 ih

private theorem Session.deliveryOrder_advance (s : Session phase payload) (a : Action) :
    (s.advance a).queue.deliveryOrder = s.queue.deliveryOrder := by
  cases result : step s.queue a with
  | mk ok queue =>
    have order := World.deliveryOrder_step s.queue a
    rw [result] at order
    cases a <;> simpa [Session.advance, result] using order

theorem Session.TransferRun.deliveryOrder {s final : Session phase payload} {actions : List Action}
    (run : TransferRun s actions final) : final.queue.deliveryOrder = s.queue.deliveryOrder := by
  induction run with
  | nil => rfl
  | cons _ _ ih => exact ih.trans (Session.deliveryOrder_advance _ _)

private theorem Session.empty_at_end (s : Session phase payload) (ready : s.Prepared) (ended : s.rx = []) :
    s.tx = [] ∧ s.queue.pending = none ∧ s.queue.outgoing = [] := by
  obtain ⟨⟨sender, receiver, outgoing, pending, incoming⟩, tx, rx⟩ := s
  obtain ⟨_, _, packets, aligned⟩ := ready
  change rx = [] at ended
  subst rx
  cases pending <;> cases outgoing <;> simp_all [Session.Aligned]

/-- The two source finish methods can close a drained pair without dropping a resident. -/
theorem Session.close_finished (s : Session phase payload) (ready : s.Prepared) (finished : s.rx = []) :
    let sender := step s.queue .closeSender
    let receiver := step sender.2 .closeReceiver
    sender.1 = true ∧ receiver.1 = true ∧ receiver.2.sender = false ∧
      receiver.2.receiver = false ∧ receiver.2.pending = none ∧
      receiver.2.deliveryOrder = s.queue.deliveryOrder := by
  obtain ⟨_, pending, _⟩ := s.empty_at_end ready finished
  obtain ⟨sender, receiver, _, _⟩ := ready
  simp [step, sender, receiver, pending, World.deliveryOrder]

/-- With all messages supplied to one open capacity-one pair, a scheduler that takes an
    enabled transfer can deliver every message in FIFO order in exactly as many provider
    steps as there are sender and receiver phases. The scheduler need not run a blocked side. -/
theorem Session.drain (s : Session phase payload) (ready : s.Prepared) :
    ∃ actions final, TransferRun s actions final ∧ actions.length = s.tx.length + s.rx.length ∧
      final.Prepared ∧ final.tx = [] ∧ final.rx = [] ∧ final.queue.pending = none ∧ final.queue.outgoing = [] ∧
      final.queue.incoming.reverse = s.queue.deliveryOrder := by
  generalize remaining : s.tx.length + s.rx.length = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases ended : s.rx = []
    · obtain ⟨tx, pending, outgoing⟩ := s.empty_at_end ready ended
      refine ⟨[], s, .nil, ?_, ready, tx, ended, pending, outgoing, ?_⟩
      · simp_all
      · simp [World.deliveryOrder, pending, outgoing]
    · obtain ⟨a, transferred, prepared, less⟩ := s.next_transfer ready ended
      have smaller : (s.advance a).tx.length + (s.advance a).rx.length < n := by omega
      obtain ⟨rest, final, run, count, complete, tx, rx, pending, outgoing, _⟩ := ih _ smaller (s.advance a) prepared rfl
      have all : TransferRun s (a :: rest) final := .cons transferred run
      refine ⟨a :: rest, final, all, ?_, complete, tx, rx, pending, outgoing, ?_⟩
      · simp only [List.length_cons]; omega
      · simpa [World.deliveryOrder, pending, outgoing] using all.deliveryOrder

#print axioms World.deliveryOrder_step
#print axioms Session.next_transfer
#print axioms Session.unique_transfer
#print axioms Session.drain
#print axioms Session.close_finished

end OwnedChannel
