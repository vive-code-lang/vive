-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Order.Launch
import ViveProofs.Scheduling.Admission.Order.Motion
import Vive.Core.Reference.Interleaving.Runnable.Alignment

namespace ViveProofs.Scheduling.Admission.Order
open Vive.Core Reference

open Vive.Compiler.Correspondence.Tasks.History (Active)
open Interleaving
open Scheduler (Activation)
variable {plan : Plan p watch} {a : Activation}

private theorem work (cur : Focus plan a.frame a.stack limit) (off : gate a = false)
    (done : Scheduler.active p cfg policy a w = .ok (t,v)) : Bounded plan limit t := by
  unfold Scheduler.active at done
  dsimp only at done
  have site := Cursor.fetched cur
  generalize a.frame.proc.code[a.frame.pc]! = ins at site done
  split at done
  · have r := plan.rule cur.mem site
    cases Hosted.bank_step done
    exact .active (Cursor.choose cur (r.1 rfl).1 (r.1 rfl).2 _)
  · have r := plan.rule cur.mem site
    cases Hosted.protocol_step done with
    | wait => exact .active cur
    | advance => exact .active (Cursor.choose cur (r.1 rfl).1 (r.1 rfl).2 _)
  · have r := plan.rule cur.mem site
    cases done
    exact .active (Cursor.choose cur (r.1 rfl).1 (r.1 rfl).2 _)
  · simp [gate,site] at off
  · exact advanceFrame cur (by change (!gate a) = true; simp [off]) done

private theorem moved (cur : Focus plan a.frame a.stack limit)
    (run : Scheduler.active p cfg policy a w = .ok (t,v)) : Move plan limit t (choice a t watch) := by
  cases flag : gate a
  · simp only [choice,flag,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    exact ⟨True.intro,work cur flag run⟩
  · exact launched cur flag run

theorem frame (cur : Focus plan a.frame a.stack limit) (run : Active p a w t v) :
    Move plan limit t (choice a t watch) := by
  cases run with
  | ran ok => exact moved cur ok
  | supplied h =>
    cases h with
    | ordinary ok => exact moved cur ok
    | waiting site =>
      simp only [choice,gate,site,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      exact ⟨True.intro,.active cur⟩
    | returned site =>
      simp only [choice,gate,site,Bool.false_and,Bool.false_eq_true,↓reduceIte]
      have r := plan.rule cur.mem site
      exact ⟨True.intro,.active (Cursor.choose cur (r.1 rfl).1 (r.1 rfl).2 _)⟩

end ViveProofs.Scheduling.Admission.Order
