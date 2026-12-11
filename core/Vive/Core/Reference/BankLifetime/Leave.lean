-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallStep
import Vive.Core.Reference.BankLifetime.Code

namespace Vive.Core.Reference.BankLifetime
namespace Linked
open Scheduler (Activation)
open Table (Flow)
open Interleaving (hit)
variable {a : Activation} {rule : Classifier}

theorem Active.ret (h : Active p need a rule) (site : a.frame.proc.code[a.frame.pc]? = some (.ret tag))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Admitted p need t rule ∧ Transition (.active a) w t z := by
  simp only [Scheduler.active,hit site] at ran
  have chain := h.stack
  cases Interleaving.frame_return site ran with
  | returned stack =>
    rw [stack] at chain
    generalize saves : a.saved = saved at chain
    cases chain with
    | root room =>
      refine ⟨.returned room,?_⟩
      simp only [Transition,positions,current,stack,saves,savedBanks]
      exact Flow.unpad
  | @resumed k ks s ss _ stack saves _ =>
    rw [stack,saves] at chain
    cases chain with
    | saved body size edge unique matched enough rest =>
      constructor
      · apply Tree.live
        refine ⟨body,?_,fun _ => edge.within tag,?_⟩
        · simpa only [restoreArgs_size] using size
        · simpa only [restoreArgs_size] using rest
      · have shift := receive (n := w.nextBank) (ss := k.caller.slots) (rs := s.banks) (skip := [])
          (child := a.banks) unique enough (parents k.parents a.frame.slots)
        simp only [List.nil_append] at shift
        simp only [Transition,positions,current,stack,saves,savedBanks,matched]
        exact Flow.unassoc.trans (shift.left (savedBanks ks ss))

theorem Active.stop (_h : Active p need a rule) (site : a.frame.proc.code[a.frame.pc]? = some .fault)
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Admitted p need t rule ∧ Transition (.active a) w t z := by
  simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
  cases ran
  exact ⟨.fault,Flow.vacate _ _⟩

theorem Active.jump (h : Active p need a rule) (site : a.frame.proc.code[a.frame.pc]? = some (.jump target))
    (ran : Scheduler.active p cfg policy a w = .ok (t,z)) :
    Admitted p need t rule ∧ Transition (.active a) w t z := by
  simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
  cases ran
  have room : target < a.frame.proc.code.size := by simpa [allows,Interleaving.Schedule.bounds] using h.code.at site
  exact ⟨.live (h.here rfl room rfl rfl rfl),.same _ _⟩

end Linked

end Vive.Core.Reference.BankLifetime
