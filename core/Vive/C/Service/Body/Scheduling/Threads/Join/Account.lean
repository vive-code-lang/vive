-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Book

/-!
# Issuing and completing native join calls

The parent can call pthread_join when its own arm has returned.
The child may still be queued or running. A pending join belongs
to that one handle until the child returns. A mandatory creation
failure terminates the process, ending all outstanding waits.
-/
namespace Vive.C.Service.Body.Scheduling.Threads.Join

structure CanCall (here : Option Entry) (lease : Lease) : Prop where
  owner : here.map Entry.lease = some lease
  started : lease.parallel
  done : (here.bind (fun e => e.caller.result)).isSome

structure Slot where
  waiting : Option Lease := none
  created : List Lease := []
  calls : List Lease := []
  returns : List Lease := []

def Slot.invoke (s : Slot) (k : Lease) := {s with waiting := some k,calls := s.calls ++ [k]}

def Slot.finish (s : Slot) : Action → Slot
  | .create k => {s with created := s.created ++ (if k.parallel then [k] else [])}
  | .retire k .. => if k.parallel then {s with waiting := none,returns := s.returns ++ [k]} else s
  | .halt _ => {s with waiting := none}
  | _ => s

def Slot.accepts (s : Slot) : Action → Prop
  | .retire k .. => k.parallel → s.waiting = some k
  | _ => True

def Slot.proper (s : Slot) (at_ : Option Entry) := ∀ h, s.waiting = some h → CanCall at_ h

def Slot.balanced (s : Slot) := s.calls = s.returns ++ s.waiting.toList

theorem Slot.balanced_invoke (ok : s.balanced) (new_ : s.waiting = none) : (Slot.invoke s h).balanced := by
  simp_all [Slot.balanced,Slot.invoke]

theorem Slot.balanced_finish (ok : s.balanced) (allow : s.accepts a) (alive : a.fatal = false) :
    (Slot.finish s a).balanced := by
  cases a <;> try exact ok
  · rename_i k l r
    by_cases yes : k.parallel
    · have waiting := allow yes
      simpa [finish,balanced,yes,waiting] using ok
    · simpa [finish,yes] using ok
  · contradiction

abbrev Book := Path → Slot

def empty : Book := fun _ => {}

def request (book : Book) (p : Path) (key : Lease) : Book :=
  fun q => if q = p then (book q).invoke key else book q

def next (book : Book) (e : Event) : Book := fun p => (book p).finish (e.use p)

def Allowed (book : Book) (e : Event) := ∀ p, (book p).accepts (e.use p)

def Proper (book : Book) (s : State) := ∀ p, (book p).proper (atPath s p)

def Balanced (book : Book) := ∀ p, (book p).balanced

theorem Balanced.request (ok : Balanced book) (fresh : (book p).waiting = none) : Balanced (Join.request book p h) := by
  intro q
  by_cases same : q = p
  · subst q
    simpa [Join.request] using Slot.balanced_invoke (ok p) fresh
  · simpa [Join.request,same] using ok q

theorem Balanced.next (ok : Balanced book) (allow : Allowed book e) (alive : e.action.fatal = false) :
    Balanced (Join.next book e) := fun p => Slot.balanced_finish (ok p) (allow p) (Event.safe alive)

end Vive.C.Service.Body.Scheduling.Threads.Join
