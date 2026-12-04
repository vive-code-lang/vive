-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Join.Pending
import Vive.C.Service.Body.Scheduling.Threads.Trace

/-!
# Calls to pthread_join interleaved with worker effects

Issuing the join can precede the child’s return. Its issuance
does not advance the worker-effect clock. The caller resumes on
successful completion only once the issued join can finish. A
thread waiting for a join leaves the other workers schedulable.
-/
namespace Vive.C.Service.Body.Scheduling.Threads.Join

open Vive.Runtime.Service (RunOptions)
open Starting (Decisions)

inductive Process (defs : Definitions) (cfg : RunOptions) (main : Wrapper) (pick : Decisions) : Nat → State → Book → Prop
  | boot (init : defs.start main.input = some a) : Process defs cfg main pick 0 (bootAt .effect a) empty
  | call (past : Process defs cfg main pick k s book) (req : CanCall (atPath s p) h) (fresh : (book p).waiting = none) :
      Process defs cfg main pick k s (request book p h)
  | effect (past : Process defs cfg main pick k s book) (live : s.1.stopped = false)
      (ran : (step defs (pick k).1 (pick k).2 s).run cfg = some z) (ok : Allowed book (mark s (pick k))) :
      Process defs cfg main pick (k+1) z (next book (mark s (pick k)))
  | stopped (past : Process defs cfg main pick k s book) (end_ : s.1.stopped) : Process defs cfg main pick (k+1) s book

variable {pick : Decisions}

theorem Process.projects (run : Process defs cfg main pick k s book) : Starting.run defs cfg main pick k = some s := by
  induction run with
  | boot h => rw [←Starting.encoded,from_boot h]; rfl
  | call _ _ _ ih => exact ih
  | effect _ live ran _ ih => rw [Starting.onward ih]; simpa [Starting.forward,live] using ran
  | stopped _ done_ ih => rw [Starting.onward ih]; simp [Starting.forward,done_]

def Rules (defs : Definitions) (cfg : RunOptions) (main : Wrapper) (pick : Decisions) :=
  ∀ k s t, Starting.run defs cfg main pick k = some s → s.1.stopped = false →
    (step defs (pick k).1 (pick k).2 s).run cfg = some t → Follows defs s (mark s (pick k)) t

theorem rules (h : Examined defs cfg main (monitor defs) n .effect .either) : Rules defs cfg main pick := by
  intro k s t got live_ ran
  obtain ⟨_,at_,ok⟩ := h.throughout (packed ∘ pick) k
  rw [Starting.encoded] at at_
  cases Option.some.inj (at_.symm.trans got)
  exact follows ok.invariant live_ ran

theorem Process.proper (run : Process defs cfg main pick k s book) (sound : Rules defs cfg main pick) : Proper book s := by
  induction run with
  | boot => intro _ _ bad; cases bad
  | call _ req _ ih => exact ih.more req
  | effect prev live ran _ ih => exact ih.next (sound _ _ _ prev.projects live ran)
  | stopped _ _ ih => exact ih

theorem safe (link : Follows defs s e t) (alive_ : t.1 ≠ .exit 70) : e.action.fatal = false := by
  cases op : e.action <;> try rfl
  have issued := link.response
  simp only [Threads.response,op] at issued
  exact (alive_ (congrArg Prod.fst (of_decide_eq_true issued))).elim

theorem Process.balanced (run : Process defs cfg main pick k s book) (sound : Rules defs cfg main pick) (alive_ : s.1 ≠ .exit 70) :
    Balanced book := by
  induction run with
  | boot => intro _; rfl
  | call _ _ fresh ih => exact (ih alive_).request fresh
  | effect prev live ran ok ih =>
    have balance := ih (fun bad => by rw [bad] at live; cases live)
    exact balance.next ok (safe (sound _ _ _ prev.projects live ran) alive_)
  | stopped _ _ ih => exact ih alive_

theorem Process.finished (run : Process defs cfg main pick k s book) (sound : Rules defs cfg main pick) (done_ : s.1 = .done c l)
    (p : Path) : (book p).waiting = none ∧ (book p).calls = (book p).returns := by
  have no := (run.proper sound).empty (by rw [done_]; rfl) p
  have eq := run.balanced sound (by simp [done_]) p
  exact ⟨no,by simpa [Slot.balanced,no] using eq⟩

end Vive.C.Service.Body.Scheduling.Threads.Join
