-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Replies
import Vive.C.Sync.Joined.Poll

/-! The signalling actor repeats compare-and-exchange until it observes its trigger. On a finite return it has made exactly one successful exchange, then posted one request to the cancellation token. Both handles retain their identities. The verifier discovers the poll through the actual source calls and checks the backedge instead of fixing instruction labels. -/
namespace Vive.C.Sync.Joined

open Core.Reference
open Library
open Runtime (Installed Profiles driver)
open Scheduled (Note)
variable {p : Core.Checked} {q : Core.CheckedProc} {lib : Installed text}

def entry (q : Core.CheckedProc) : Point := .first q actor

def immediate (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) (i : Nat) : Option UInt64 := do
  let t := walk p q pt
  let .step (.call _ _ args _) .. ← (q.code[t.pc]? : Option Core.Instr) | none
  let .word (.lit n) ← t.slots[(←args[i]?)]? | none
  return n

inductive Signals (k id trigger target : UInt64) : List Note → Prop
  | done : Signals k id trigger target [compared id trigger target trigger,sent k]
  | again (miss : w ≠ trigger) (more : Signals k id trigger target xs) :
    Signals k id trigger target (compared id trigger target w :: xs)

structure Signaler (p : Core.Checked) (q : Core.CheckedProc) where
  trigger : UInt64
  target : UInt64
  vacant : VacantLocals q q.decl.locals.length
  pt : Point
  start : Begins p q (entry q) pt
  op : Visit p q pt (.compare trigger target)
  branch : Compare p q (op.next true) trigger
  loop : Begins p q (branch.next false) pt
  signal : Visit p q (branch.next true) .signal
  stop : Finish p q (signal.next true) true actor

def signaler? (p : Core.Checked) (q : Core.CheckedProc) : Option (Signaler p q) := do
  let pt := header p q (entry q)
  let trigger ← immediate p q pt 1
  let target ← immediate p q pt 2
  let op ← visit? p q pt (.compare trigger target)
  let branch ← compare? p q (op.next true) trigger
  let signal ← visit? p q (branch.next true) .signal
  let stop ← finish? p q (signal.next true) true actor
  if ok : VacantLocals q q.decl.locals.length ∧ Begins p q (entry q) pt ∧ Begins p q (branch.next false) pt then
    some ⟨trigger,target,ok.1,pt,ok.2.1,op,branch,ok.2.2,signal,stop.down⟩
  else none

variable (v : Signaler p q) (profile : Profiles p)
include profile

theorem Signaler.poll {s : State} {xs : List Note}
    (ran : run (driver lib e) p q v.pt s xs tag slots) :
    Signals s.token s.count v.trigger v.target xs ∧ tag = true ∧ Prefix ((env s).slots actor) slots := by
  obtain ⟨old,ys,rfl,tail⟩ := v.op.observed profile ran rfl
  have next_ := v.branch.selected tail
  change run _ _ _ (v.branch.next (old == v.trigger)) _ _ _ _ at next_
  by_cases ok : old = v.trigger
  · subst old
    rw [beq_self_eq_true] at next_
    obtain ⟨zs,rfl,ret⟩ := v.signal.sent profile next_ rfl
    obtain ⟨rfl,rfl,prefix_⟩ := finished v.stop ret
    exact ⟨.done,rfl,prefix_⟩
  · rw [beq_eq_false_iff_ne.mpr ok] at next_
    obtain ⟨_,start_⟩ := v.loop.reaches next_
    obtain ⟨calls,b,vals⟩ := Signaler.poll start_
    exact ⟨.again ok calls,b,vals⟩
termination_by xs.length

theorem Signaler.called {s : State} (ran : call (driver lib e) p q actor s xs tag slots) :
    Signals s.token s.count v.trigger v.target xs ∧ tag = true ∧ Prefix ((env s).slots actor) slots := by
  obtain ⟨_,first_⟩ := v.start.reaches (begins v.vacant ran)
  have out := v.poll profile first_
  exact out

end Vive.C.Sync.Joined
