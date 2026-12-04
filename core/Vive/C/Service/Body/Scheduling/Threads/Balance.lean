-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Book

/-!
# Aligning the starts and retirements of each frame incarnation

At any path, the sequence of reservations before a given join
is the sequence of its preceding retirements followed by this
precise outstanding lease. The same equation holds for each arm
invocation. A completed scope has executed each arm exactly once.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

inductive Ledger (p : Path) : Option Entry → List Event → Option Entry → Prop
  | done : Ledger p s [] s
  | next {e : Event} {s t : Option Entry} {es : List Event} {z : Option Entry} (rule : (e.use p).valid s t) (tail : Ledger p t es z) : Ledger p s (e::es) z

def arrivals (p : Path) (a : Point) (es : List Event) := es.filterMap (fun e => arrival a (e.use p))

def retirements (p : Path) (es : List Event) := es.filterMap (fun e => retired (e.use p))

def Normal (es : List Event) := ∀ e ∈ es, e.action.fatal = false

theorem filter_head (f : α → Option β) : (x::xs).filterMap f = (f x).toList ++ xs.filterMap f := by
  cases h : f x <;> simp [h]

theorem Ledger.balance (log : Ledger p s es t) (ok : Normal es) (point : Point) :
    owing point s ++ arrivals p point es = retirements p es ++ owing point t := by
  induction log with
  | done => simp [arrivals,retirements]
  | @next e s t es z rule _ ih =>
    have first := Action.balance rule (Event.safe (p := p) (ok e (by simp))) point
    have more := ih (fun k mem => ok k (List.mem_cons_of_mem _ mem))
    simp only [arrivals,retirements,filter_head,←List.append_assoc]
    rw [first,List.append_assoc]
    rw [show owing point t ++ List.filterMap (fun e : Event => arrival point (e.use p)) es = _ from more]
    simp [retirements,List.append_assoc]

theorem Ledger.prefix_ (log : Ledger p x (xs ++ e::ys) z) :
    ∃ s t, Ledger p x xs s ∧ (Event.use e p).valid s t ∧ Ledger p t ys z := by
  induction xs generalizing x with
  | nil => cases log with | next h tail => exact ⟨_,_,.done,h,tail⟩
  | cons _ xs ih =>
    cases log with
    | next h tail =>
      obtain ⟨s,t,past,next,rest⟩ := ih tail
      exact ⟨s,t,.next h past,next,rest⟩

theorem complete (point : Point) : owing point (some ⟨key,.complete a,.complete b⟩) = [key] := by
  cases point with
  | frame => rfl
  | run side => cases side <;> rfl

theorem Ledger.discharge (log : Ledger p none (past ++ e::future) t) (ok : Normal past)
    (join : Event.use e p = .retire key a b) (point : Point) :
    arrivals p point past = retirements p past ++ [key] := by
  obtain ⟨s,z,prefix_,link,_⟩ := log.prefix_
  rw [join] at link
  have balance := prefix_.balance ok point
  rw [link.1,complete] at balance
  exact balance

def handles (p : Path) (point : Point) (es : List Event) := (arrivals p point es).filter Lease.parallel

def joined (p : Path) (es : List Event) := (retirements p es).filter Lease.parallel

def outstanding (point : Point) (s : Option Entry) := (owing point s).filter Lease.parallel

theorem Ledger.handles (log : Ledger p none es t) (ok : Normal es) (point : Point) :
    Threads.handles p point es = joined p es ++ outstanding point t := by
  have balance := congrArg (List.filter Lease.parallel) (log.balance ok point)
  simpa [Threads.handles,joined,outstanding,owing] using balance

theorem Ledger.incarnation (log : Ledger p none (past ++ e::future) t) (ok : Normal past)
    (join : Event.use e p = .retire key a b) (thread : key.parallel) (point : Point) :
    Threads.handles p point past = joined p past ++ [key] := by
  rw [Threads.handles,log.discharge ok join point]
  simp [joined,thread]

theorem Ledger.reclaimed (log : Ledger p none es none) (ok : Normal es) (point : Point) :
    Threads.handles p point es = joined p es := by
  simpa [outstanding,owing] using log.handles ok point

end Vive.C.Service.Body.Scheduling.Threads
