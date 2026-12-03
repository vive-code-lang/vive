-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Selected.Model

/-! Obtain the selected execution comparison from the closed serial
provider, or from a scheduler comparison that can switch engines. -/
namespace Vive.Compiler.Optimization.Selected
open Core Reference
open FrameOccupancy.Composition (Inputs)
open Banks (scheduled grantsFor)
variable {p q : Checked} {a b : CheckedProc} {args : Slots} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {mem : Memory}

theorem plain (pick : scheduled p = false) : dispatch p a args cfg policy mem fuel =
    Machine.exec p policy fuel (Machine.frame a args) [] mem := by simp [dispatch,pick]

theorem uses (pick : scheduled p) : dispatch p a args cfg policy mem fuel =
    (Scheduler.execute p a args (grantsFor a) cfg policy fuel mem).map Banks.data := by simp [dispatch,pick]

theorem serial (pick : scheduled p = false) (selected : p.findProc? root = some a) :
    Runs p a args cfg policy mem (v,next) ↔ Outcome p root policy Provider.closed args mem () v next () := by
  constructor
  · rintro ⟨⟨stop,n⟩,⟨fuel,exec⟩,reply⟩
    cases reply
    rw [plain pick] at exec
    exact ⟨_,_,selected,Provider.Execution.of_exec exec,rfl⟩
  · rintro ⟨proc,stop,found,ran,view⟩
    cases Option.some.inj (found.symm.trans selected)
    obtain ⟨fuel,exec⟩ := ran.closed.2
    exact ⟨(stop,next),⟨fuel,by rwa [plain pick]⟩,by simp [response,view]⟩

theorem fromSerial (c : Optimization.Certificate p q root mode) (left : p.findProc? root = some a)
    (right : q.findProc? root = some b) (picked : scheduled p = false) (built : scheduled q = false) :
    Pair p q a b := by
  rintro _ input _ _ _ ⟨v,m⟩
  rw [serial picked left,serial built right]
  exact c.outcomes (c.requires_of left input (by intro _ _ _ _ _ _ _ _ _ _ bad; exact bad.elim))

theorem schedule (pick : scheduled p) :
    Reached (dispatch p a args cfg policy mem) out ↔
      Banks.Completes p a args (grantsFor a) cfg policy mem Banks.data out := by
  constructor
  · rintro ⟨n,ran⟩
    rw [uses pick] at ran
    cases step : Scheduler.execute p a args (grantsFor a) cfg policy n mem <;>
      simp only [step,Except.map] at ran <;> cases ran
    exact ⟨n,_,step,rfl⟩
  · rintro ⟨n,_,ran,rfl⟩
    exact ⟨n,by rw [uses pick,ran]; rfl⟩

private theorem reached :
    Reached (dispatch p a args cfg policy mem) out ↔
      if scheduled p then Banks.Completes p a args (grantsFor a) cfg policy mem Banks.data out
      else ∃ fuel, Machine.exec p policy fuel (Machine.frame a args) [] mem = .ok out := by
  split
  · exact schedule (by assumption)
  · rename_i h
    simp only [Reached,plain (Bool.eq_false_iff.mpr h)]

theorem fromBanks (c : Banks.Selected p q root) : Pair p q c.before c.after := by
  intro args inputs cfg policy mem out
  have both (v) : Reached (dispatch p c.before args cfg policy mem) v ↔ Reached (dispatch q c.after args cfg policy mem) v := by
    rw [schedule c.original,reached,c.chosen inputs.arity]
    simp only [grantsFor,c.accepted.layout.2.2.2.1]
  simp only [Runs,Gives,both,c.accepted.layout.1]

end Vive.Compiler.Optimization.Selected
