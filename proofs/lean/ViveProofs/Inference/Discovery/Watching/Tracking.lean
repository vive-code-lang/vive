-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Watching.Queues

/-! Across a scan, subscribers of an unresolved original slot
    either follow its new representative or join the work queue
    when that slot receives a concrete type. This invariant
    composes through fresh lexical allocations and scope changes. -/

namespace ViveProofs.Inference.Discovery.Watching

open Vive.Surface Vive.Surface.Elaboration
open Unification

open PrivateInputs (Snapshot Agenda)

structure Tracking (before after : Snapshot old) : Prop where
  current : after.pending.queue.current = before.pending.queue.current
  todo : before.pending.queue.todo ⊆ after.pending.queue.todo
  flags : Scheduled before.pending.queue → Scheduled after.pending.queue
  known : ∀ v, v < before.forest.nodes.size → live before.forest v = none → live after.forest v = none
  follows : Scheduled before.pending.queue → ∀ v, v < before.forest.nodes.size → ∀ r deps,
    live before.forest v = some r → before.pending.queue.watch[r]? = some deps →
    Follows after.pending.queue (live after.forest v) deps

theorem Tracking.from_event {q z : Snapshot old} (signal : Signal q.pending.queue z.pending.queue event)
    (class_ : ∀ v, v < q.forest.nodes.size → live z.forest v = revise event (live q.forest v)) :
    Tracking q z := by
  refine ⟨signal.current,signal.todo,signal.flags,?_,?_⟩
  · intro v b known_
    rw [class_ _ b,known_]
    cases event <;> rfl
  · intro flags_ v bound r deps hit seen
    rw [class_ v bound,hit]
    exact signal.readers flags_ _ _ seen

theorem Tracking.still {q z : Snapshot old} (queue_ : z.pending = q.pending) (eq : z.forest = q.forest) : Tracking q z :=
  .from_event (event := .unchanged) (by rw [queue_]; exact .refl _) (fun _ _ => by rw [eq]; rfl)

theorem Tracking.replace {q z w : Snapshot old} (h : Tracking q z) (forest : w.forest = z.forest)
    (queue_ : w.pending = z.pending) : Tracking q w := by
  obtain ⟨a,b,c,d,e⟩ := h
  constructor <;> simp only [forest,queue_] <;> assumption

theorem Tracking.then (a : Tracking q z) (b : Tracking z w) (extent : q.forest.nodes.size ≤ z.forest.nodes.size) :
    Tracking q w := by
  refine ⟨b.current.trans a.current,fun _ h => b.todo (a.todo h),fun h => b.flags (a.flags h),?_,?_⟩
  · exact fun i hi seen => b.known _ (Nat.lt_of_lt_of_le hi extent) (a.known _ hi seen)
  · intro ready_ v bound r deps old_ before
    have next := a.follows ready_ v bound r deps old_ before
    have slot := Nat.lt_of_lt_of_le bound extent
    cases mid : live z.forest v with
    | none =>
      rw [mid] at next
      rw [b.known _ slot mid]
      exact fun i mem => b.todo (next i mem)
    | some key =>
      rw [mid] at next
      obtain ⟨more,found,inc⟩ := next
      exact (b.follows (a.flags ready_) v slot key more mid found).weaken inc

def Rooted (n : Nat) (f : Forest) (work : Agenda) :=
  ∀ v, v < n → ∀ r, live f v = some r → ∃ deps, work.watch[r]? = some deps

structure Ready (n : Nat) (f : Forest) (work : Agenda) : Prop where
  flags : Scheduled work
  rooted : Rooted n f work

def Waiting (f : Forest) (work : Agenda) (v : Var) (i : Nat) :=
  ∃ r deps, live f v = some r ∧ work.watch[r]? = some deps ∧ i ∈ deps

def PendingAt (f : Forest) (work : Agenda) (v : Var) (i : Nat) := i ∈ work.todo ∨ Waiting f work v i

theorem Tracking.ready (h : Tracking q z) (extent : n ≤ q.forest.nodes.size) (active : Ready n q.forest q.pending.queue) :
    Ready n z.forest z.pending.queue := by
  refine ⟨h.flags active.flags,?_⟩
  intro v small r tail
  have bound := Nat.lt_of_lt_of_le small extent
  cases before : live q.forest v with
  | none => rw [h.known v bound before] at tail; cases tail
  | some key =>
    obtain ⟨deps,found⟩ := active.rooted v small key before
    have more := h.follows active.flags v bound key deps before found
    rw [tail] at more
    obtain ⟨v,eq,_⟩ := more
    exact ⟨v,eq⟩

theorem Tracking.pending (h : Tracking q z) (active : Scheduled q.pending.queue) (slot : v < q.forest.nodes.size)
    (seen : PendingAt q.forest q.pending.queue v i) : PendingAt z.forest z.pending.queue v i := by
  rcases seen with queued|⟨r,deps,prior,entry,body⟩
  · exact .inl (h.todo queued)
  have step := h.follows active v slot r deps prior entry
  cases last : live z.forest v with
  | none =>
    rw [last] at step
    exact .inl (step _ body)
  | some dest =>
    rw [last] at step
    obtain ⟨more,entry,kept⟩ := step
    exact .inr ⟨dest,more,last,entry,kept _ body⟩

theorem PendingAt.unresolved (h : PendingAt f work v i) (miss : i ∉ work.todo) : typeAt f v = none := by
  obtain ⟨r,_,live_,_⟩ := h.resolve_left miss
  exact ((live_iff ..).mp live_).2

theorem Tracking.wakes (h : Tracking q z) (flags_ : Scheduled q.pending.queue) (slot : v < q.forest.nodes.size)
    (registered : Waiting q.forest q.pending.queue v i) (value : typeAt z.forest v = some ty) :
    i ∈ z.pending.queue.todo := by
  rcases h.pending flags_ slot (.inr registered) with queued|⟨r,_,open_,_⟩
  · exact queued
  have free := ((live_iff ..).mp open_).2
  rw [value] at free
  cases free

theorem Tracking.waiting (h : Tracking q z) (flags_ : Scheduled q.pending.queue) (slot : v < q.forest.nodes.size)
    (registered : Waiting q.forest q.pending.queue v i) (value : typeAt z.forest v = none) :
    Waiting z.forest z.pending.queue v i := by
  obtain ⟨r,ds,open_,entry,mem⟩ := registered
  have moves := h.follows flags_ v slot r ds open_ entry
  have active : live z.forest v = some (root z.forest v) := by simp [live,value]
  rw [active] at moves
  obtain ⟨next,seen,all⟩ := moves
  exact ⟨_,next,active,seen,all i mem⟩

end ViveProofs.Inference.Discovery.Watching
