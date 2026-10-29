-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Choice

namespace OwnedChannel.Choice.Progress
open Vive.Protocol

/-- Any finite chosen route of the sender's session. Data and either selected
    label are real protocol emissions, and the remaining session must finish. -/
inductive Route (view : α → Value) : Vive.Protocol.Session → List (Message α) → Prop where
  | done : Route view .done []
  | cons : Emit s (m.wire view) next → Route view next rest → Route view s (m :: rest)

private def afterPacket (s : Vive.Protocol.Session) (m : Packet) : Option Vive.Protocol.Session :=
  match s, m with
  | .send _ t, .data _ => some t
  | .select l _, .left => some l
  | .select _ r, .right => some r
  | _, _ => none

private theorem emitted_next (h : Emit s m t) : afterPacket s m = some t := by
  cases h <;> rfl

private theorem unique_next (a : Emit s m left) (b : Emit s m right) : left = right :=
  Option.some.inj ((emitted_next a).symm.trans (emitted_next b))

private def tag : Message α → Option Bool
  | .left => some false | .right => some true | .data _ => none

/-- Both handles remain open until the sender's finite route is drained.
    An offered label holds the receiving endpoint until its local match. -/
structure Frame (α : Type) where
  tx : Vive.Protocol.Session
  rx : Vive.Protocol.Session
  todo : List (Message α)
  resident : Option (Message α)
  delivered : List (Message α)
  held : Option Bool

def Frame.lane (s : Frame α) : Lane α :=
  ⟨s.tx,s.rx,⟨true,true,s.todo,s.resident,s.delivered⟩⟩

def Frame.Ready (s : Frame α) (view : α → Value) :=
  s.lane.Aligned view ∧ Route view s.tx s.todo

private def owed : Option β → Nat
  | some _ => 1 | none => 0

def Frame.remaining (s : Frame α) : Nat :=
  (s.todo.map (fun m => 2 + owed (tag m))).sum +
  (s.resident.map (fun m => 1 + owed (tag m))).getD 0 + owed s.held

def Frame.order (s : Frame α) := s.delivered.reverse ++ s.resident.toList ++ s.todo

inductive Event where | send | take | resolve (right : Bool)

inductive Advance (view : α → Value) : Frame α → Event → Frame α → Prop where
  | send (emitted : Emit tx (m.wire view) next) :
    Advance view ⟨tx,rx,m::rest,none,ys,held⟩ .send ⟨next,rx,rest,some m,ys,held⟩
  | take : Advance view ⟨tx,rx,rest,some m,ys,none⟩ .take
      ⟨tx,dual tx,rest,none,m::ys,tag m⟩
  | resolve : Advance view ⟨tx,rx,rest,slot,ys,some b⟩ (.resolve b)
      ⟨tx,rx,rest,slot,ys,none⟩

def Provider (view : α → Value) (s t : Frame α) : Event → Prop
  | .send => Move view s.lane .send t.lane
  | .take => Move view s.lane .receive t.lane
  | .resolve b => s.held = some b ∧ t.held = none ∧ t.lane = s.lane

/-- Both physical events are steps of the existing queue and protocol. The
    local event consumes its exact tag and has no effect on the channel. -/
theorem Advance.provider (h : Advance view s event t) : Provider view s t event := by
  cases h with
  | send emitted => exact Move.send rfl rfl emitted
  | take => exact Move.receive rfl
  | resolve => exact ⟨rfl,rfl,rfl⟩

theorem Advance.ready (a : Advance view s event t) (h : s.Ready view) : t.Ready view := by
  obtain ⟨aligned,route⟩ := h
  cases a with
  | send emitted =>
    constructor
    · exact (Move.send rfl rfl emitted).aligned aligned
    · cases route with
      | cons initial tail =>
        cases unique_next initial emitted
        exact tail
  | take => exact ⟨(Move.receive rfl).aligned aligned,route⟩
  | resolve => exact ⟨aligned,route⟩

theorem Advance.order (a : Advance view s event t) : t.order = s.order := by
  cases a <;> simp [Frame.order,List.append_assoc]

theorem Advance.cost (a : Advance view s event t) : s.remaining = t.remaining + 1 := by
  cases a <;> simp [Frame.remaining,owed] <;> omega

theorem quiescent {s : Frame α} (h : s.Ready view) (zero : s.remaining = 0) :
    s.tx = .done ∧ s.rx = .done ∧ s.todo = [] ∧ s.resident = none ∧ s.held = none := by
  obtain ⟨tx,rx,xs,slot,ys,held⟩ := s
  obtain ⟨aligned,route⟩ := h
  cases xs <;> cases slot <;> cases held <;> simp_all [Frame.remaining,owed]
  cases route
  simpa [Frame.lane,Lane.Aligned] using congrArg dual aligned.symm

theorem enabled {s : Frame α} (h : s.Ready view) (work : s.remaining ≠ 0) :
    ∃ event t, Advance view s event t := by
  obtain ⟨tx,rx,xs,slot,ys,held⟩ := s
  cases held with
  | some b => exact ⟨_,_,.resolve⟩
  | none =>
    cases slot with
    | some m => exact ⟨_,_,.take⟩
    | none =>
      cases xs with
      | nil => exact False.elim (work rfl)
      | cons m tail =>
        obtain ⟨_,route⟩ := h
        cases route with
        | cons emitted rest => exact ⟨_,_,.send emitted⟩

inductive Run (view : α → Value) : Frame α → List Event → Frame α → Prop where
  | nil : Run view s [] s
  | cons : Advance view s event t → Run view t events u → Run view s (event::events) u

theorem Run.count (r : Run view s events t) : s.remaining = events.length + t.remaining := by
  induction r with
  | nil => simp
  | cons action _ ih => have := action.cost; simp; omega

theorem Run.order (r : Run view s events t) : t.order = s.order := by
  induction r with
  | nil => rfl
  | cons a _ ih => exact ih.trans a.order

theorem finish (s : Frame α) (h : s.Ready view) :
    ∃ events t, Run view s events t ∧ t.Ready view ∧ t.remaining = 0 := by
  if zero : s.remaining = 0 then exact ⟨[],s,.nil,h,zero⟩
  else
    obtain ⟨event,t,a⟩ := enabled h zero
    obtain ⟨events,u,r,ready,closed⟩ := finish t (a.ready h)
    exact ⟨event::events,u,.cons a r,ready,closed⟩
termination_by s.remaining
decreasing_by have := a.cost; omega

def initial (plan : Vive.Protocol.Session) (messages : List (Message α)) : Frame α :=
  ⟨plan,dual plan,messages,none,[],none⟩

def labels (messages : List (Message α)) : Nat := (messages.map (fun m => owed (tag m))).sum

private theorem costs (xs : List (Message α)) :
    (xs.map (fun m => 2 + owed (tag m))).sum = 2 * xs.length + labels xs := by
  unfold labels
  induction xs with
  | nil => rfl
  | cons m xs ih => simp [ih]; omega

/-- A finite route with n packets and b branch labels needs exactly 2n+b
    successful operations before both ends can close. Every sent owner is
    received in FIFO order, including when the sender advances during a match. -/
theorem complete (route : Route view plan messages) :
    ∃ events final, Run view (initial plan messages) events final ∧
      events.length = 2 * messages.length + labels messages ∧
      final.delivered.reverse = messages ∧ final.tx = .done ∧ final.rx = .done ∧
      final.resident = none ∧ final.held = none ∧
      (step final.lane.queue .closeSender).1 = true ∧
      (step (step final.lane.queue .closeSender).2 .closeReceiver).1 = true := by
  have ready : (initial plan messages).Ready view :=
    ⟨by simpa [initial,Frame.lane,opened] using opened_aligned plan messages view,route⟩
  obtain ⟨events,t,r,ends,zero⟩ := finish (initial plan messages) ready
  obtain ⟨tx,rx,empty,slot,free⟩ := quiescent ends zero
  refine ⟨events,t,r,?_,?_,tx,rx,slot,free,?_,?_⟩
  · have count := r.count
    rw [zero,Nat.add_zero] at count
    calc
      events.length = (initial plan messages).remaining := count.symm
      _ = _ := by
        change (messages.map (fun m => 2 + owed (tag m))).sum + 0 + 0 = _
        simpa using costs messages
  · simpa [initial,Frame.order,slot,empty] using r.order
  · rfl
  · simp [Frame.lane,step,slot]

/-- The second label can occupy the channel before the first match, and the
    owner can occupy it before the second match. Both delayed choices keep
    their labels and the receiver ultimately gets the original owner. -/
theorem delayed_two_labels (view : α → Value) (owner : α) :
    let plan : Vive.Protocol.Session := .select (.select .done (.send (view owner).kind .done)) .done
    Run view (initial plan [.left,.right,.data owner])
      [.send,.take,.send,.resolve false,.take,.send,.resolve true,.take]
      ⟨.done,.done,[],none,[.data owner,.right,.left],none⟩ := by
  exact .cons (.send .left) (.cons .take (.cons (.send .right) (.cons .resolve
    (.cons .take (.cons (.send .send) (.cons .resolve (.cons .take .nil)))))))

end OwnedChannel.Choice.Progress

#print axioms OwnedChannel.Choice.Progress.Advance.provider
#print axioms OwnedChannel.Choice.Progress.Advance.cost
#print axioms OwnedChannel.Choice.Progress.enabled
#print axioms OwnedChannel.Choice.Progress.complete

#print axioms OwnedChannel.Choice.Progress.delayed_two_labels
