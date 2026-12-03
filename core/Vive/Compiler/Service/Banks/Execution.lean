-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Banks
import Vive.Core.Result
import Vive.Core.Reference.Interleaving.Running

/-!
# Bank effects of the reference scheduler's actual transitions

A call and a committed fork gather the rows at their actual operands. Return
and join publish the formal prefixes at those same positions. The C service's
shared reservation and pointer operations calculate the projected rows and
next counter on each of these transitions.
-/
namespace Vive.Compiler.Service.Banks.Execution

open Core Reference Scheduler
open Interleaving (hit)
open Vive.C.Service (Row)
open Vive.C.Service.Banks (Table)
variable {p : Checked} {a : Activation} {w z : World} {policy : RunPolicy}

theorem boot (root : CheckedProc) (args : Slots) (g : Runtime.Service.Grants) (m : Memory) (id : Nat) :
    let (t,w) := Scheduler.boot root args g m id
    ∃ a, t = Task.active a ∧
      C.Service.Banks.enter (Row.initial args.size) root.decl.locals.length C.Service.Banks.first =
        (table a.banks,w.nextBank.toUInt64) := by
  have rows : Row.initial args.size = table (System.initial args.size).toArray := by
    simp [Row.initial,table,System.initial,System.Row.empty,encode]
  dsimp only [Scheduler.boot]
  refine ⟨_,rfl,?_⟩
  rw [rows]
  exact entering {protocols := g.shared,memory := m} _ _

theorem moved (ins : a.frame.proc.code[a.frame.pc]? = some (.step (.move src dst) y n))
    (live : liveAt a.frame.slots src = .ok value)
    (hs : src < a.banks.size) (hd : dst < a.banks.size) :
    ∃ next, Scheduler.active p cfg policy a w = .ok (.active next,w) ∧ next.frame.pc = y ∧
      C.Service.Banks.swap (table a.banks) src dst = .ok (table next.banks) := by
  simp [Scheduler.active,Scheduler.advanceFrame,hit ins,Scheduler.allocation?,
    Machine.advance,ins,runOp,live,bind,Except.bind,pure,Except.pure]
  exact exchange a.banks src dst hs hd

theorem refused (ins : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (deny : policy.admitParallel = false) (conditional : a.frame.proc.decl.body[a.frame.pc]!.totalFork = false) :
    Scheduler.active p cfg policy a w = .ok (.active {a with frame := {a.frame with pc := n}},w) := by
  simp [Scheduler.active,hit ins,deny,conditional,pure,Except.pure]

theorem launched (ins : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (site : Parallel.site a.frame.proc a.frame.pc = .ok s)
    (l : Machine.findProc p s.left.name = .ok q) (r : Machine.findProc p s.right.name = .ok u)
    (lh : ∀ i ∈ s.left.slots, i < a.banks.size) (rh : ∀ i ∈ s.right.slots, i < a.banks.size)
    (ran : Scheduler.active p cfg policy a w = .ok (.joining parent s cut (.active left) (.active right),z)) :
    ∃ ls rs, C.Service.Banks.gather (table a.banks) s.left.slots = .ok ls ∧
      C.Service.Banks.gather (table a.banks) s.right.slots = .ok rs ∧
      C.Service.Banks.fork ls rs q.decl.locals.length u.decl.locals.length w.nextBank.toUInt64 =
        (table left.banks, table right.banks, z.nextBank.toUInt64) := by
  simp only [Scheduler.active,hit ins] at ran
  split at ran
  · cases ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  simp only [site,l,r,Except.bind,pure,Except.pure,bind] at ran
  split at ran <;> try contradiction
  cases ran
  refine ⟨_,_,passing _ _ lh,passing _ _ rh,?_⟩
  rw [←CallSlots.gather_eq,←CallSlots.gather_eq]
  exact launching _ _ _ _ _

theorem joined (l : s.left.slots.length ≤ lb.size) (r : s.right.slots.length ≤ rb.size)
    (ran : Scheduler.step p cfg policy tick w
      (.joining a s cut (.returned (.returned x xs) lc lb) (.returned (.returned y ys) rc rb)) = .ok (.active parent,z)) :
    C.Service.Banks.publish (C.Service.Banks.publish (table a.banks) s.left.slots (table lb))
      s.right.slots (table rb) = table parent.banks ∧ z = w := by
  simp only [Scheduler.step,Scheduler.visit] at ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  cases ran
  rw [returning _ _ _ l,returning _ _ _ r,←CallSlots.restore_eq,←CallSlots.restore_eq]
  exact ⟨rfl,rfl⟩

theorem called (ins : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts ids ws) y n))
    (passed : prepareCall a.frame.slots ids ws = .ok (some (values,parents)))
    (found : Machine.findProc p name = .ok q)
    (valid : ∀ i ∈ ids, i < a.banks.size)
    (ran : Scheduler.active p cfg policy a w = .ok (.active child,z)) :
    ∃ args, C.Service.Banks.gather (table a.banks) ids = .ok args ∧
      C.Service.Banks.enter args q.decl.locals.length w.nextBank.toUInt64 = (table child.banks,z.nextBank.toUInt64) := by
  simp only [Scheduler.active,Scheduler.advanceFrame,hit ins,Scheduler.allocation?,Machine.advance,ins,pure_bind] at ran
  obtain ⟨_,enter,ran⟩ := Result.bind_ok ran
  obtain ⟨_,got,step⟩ := Result.bind_ok enter
  cases Except.ok.inj (passed.symm.trans got)
  obtain ⟨_,loaded,done⟩ := Result.bind_ok step
  cases Except.ok.inj (found.symm.trans loaded)
  split at done <;> try contradiction
  cases done
  simp only [List.length_cons,Nat.add_one_ne_self,beq_iff_eq,Bool.and_eq_true,and_false,if_false,pure_bind] at ran
  obtain ⟨⟨_,_⟩,_,ran⟩ := Result.bind_ok ran
  cases ran
  refine ⟨_,passing _ _ valid,?_⟩
  rw [←CallSlots.gather_eq]
  exact entering _ _ _

theorem returned (ins : a.frame.proc.code[a.frame.pc]? = some (.ret tag))
    (stack : a.stack = k::ks) (saved : a.saved = caller::ss) (size : caller.actuals.length ≤ a.banks.size)
    (ran : Scheduler.active p cfg policy a w = .ok (.active parent,z)) :
    C.Service.Banks.publish (table caller.banks) caller.actuals (table a.banks) = table parent.banks ∧ z = w := by
  simp only [Scheduler.active,Scheduler.advanceFrame,hit ins,Scheduler.allocation?,Machine.advance,ins,stack,saved,pure_bind] at ran
  obtain ⟨_,_,ran⟩ := Result.bind_ok ran
  cases ran
  rw [returning _ _ _ size,←CallSlots.restore_eq]
  exact ⟨rfl,rfl⟩

end Vive.Compiler.Service.Banks.Execution
