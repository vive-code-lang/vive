-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Signal

/-! The second actor clones its counter, performs the starting increment, polls the token, and on cancellation increments the counter in its failure cleanup before releasing the clone. The selected source graph supplies both increment amounts. Every finite return has the refusal status and the two original handles. -/
namespace Vive.C.Sync.Joined

open Core.Reference
open Library
open Runtime (Installed Profiles driver)
open Scheduled (Note)
variable {p : Core.Checked} {q : Core.CheckedProc} {lib : Installed text}

inductive Polls (t k add : UInt64) : List Note → Prop
  | again (tail : Polls t k add xs) : Polls t k add (loaded t 0 :: xs)
  | stop (signalled : w ≠ 0) : Polls t k add [loaded t w,added k add old,dropped k]

inductive Work (t k inc add : UInt64) : List Note → Prop
  | entry (tail : Polls t k add xs) : Work t k inc add (cloned k :: added k inc old :: xs)

structure Worker (p : Core.Checked) (q : Core.CheckedProc) where
  inc : UInt64
  add : UInt64
  vacant : VacantLocals q q.decl.locals.length
  acquire : Visit p q (entry q) .clone
  ready : Visit p q (acquire.next true) (.increase inc)
  pt : Point
  start : Begins p q (ready.next true) pt
  check : Visit p q pt .check
  loop : Begins p q (check.next true) pt
  cleanup : Visit p q (check.next false) (.increase add)
  release : Visit p q (cleanup.next true) .release
  stop : Finish p q (release.next true) false actor

def worker? (p : Core.Checked) (q : Core.CheckedProc) : Option (Worker p q) := do
  let acquire ← visit? p q (entry q) .clone
  let inc ← immediate p q (acquire.next true) 1
  let ready ← visit? p q (acquire.next true) (.increase inc)
  let pt := walk p q (ready.next true)
  let check ← visit? p q pt .check
  let add ← immediate p q (check.next false) 1
  let cleanup ← visit? p q (check.next false) (.increase add)
  let release ← visit? p q (cleanup.next true) .release
  let stop ← finish? p q (release.next true) false actor
  if ok : VacantLocals q q.decl.locals.length ∧ Begins p q (ready.next true) pt ∧ Begins p q (check.next true) pt then
    some ⟨inc,add,ok.1,acquire,ready,pt,ok.2.1,check,ok.2.2,cleanup,release,stop.down⟩
  else none

variable (v : Worker p q) (profile : Profiles p)
include profile

theorem Worker.poll {s : State} {xs : List Note} (ran : run (driver lib e) p q v.pt s xs tag slots) :
    Polls s.token s.count v.add xs ∧ tag = false ∧ Prefix ((env s).slots actor) slots := by
  obtain ⟨w,ys,rfl,tail⟩ := v.check.checked profile ran
  by_cases eq : w = 0
  · subst w
    obtain ⟨_,start_⟩ := v.loop.reaches tail
    obtain ⟨calls,b,vals⟩ := Worker.poll start_
    exact ⟨.again calls,b,vals⟩
  · rw [beq_eq_false_iff_ne.mpr eq] at tail
    obtain ⟨n,zs,rfl,after_⟩ := v.cleanup.observed profile tail rfl
    obtain ⟨rest,rfl,cont⟩ := v.release.sent profile after_ rfl
    obtain ⟨rfl,rfl,prefix_⟩ := finished v.stop cont
    exact ⟨.stop eq,rfl,prefix_⟩
termination_by xs.length

theorem Worker.called {s : State} (ran : call (driver lib e) p q actor s xs tag slots) :
    Work s.token s.count v.inc v.add xs ∧ tag = false ∧ Prefix ((env s).slots actor) slots := by
  obtain ⟨_,rfl,tail⟩ := v.acquire.sent profile (begins v.vacant ran) rfl
  obtain ⟨old,_,rfl,started⟩ := v.ready.observed profile tail rfl
  obtain ⟨_,initial_⟩ := v.start.reaches started
  obtain ⟨res,no,vals⟩ := v.poll profile initial_
  exact ⟨.entry res,no,vals⟩

end Vive.C.Sync.Joined
