-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Cancel.Select

/-! An empty input succeeds with zero and makes no
    callback. Every nonempty input invokes the bound
    closure on its first window, propagates the worker’s
    fault, and leaves memory unchanged. -/
namespace Vive.Core.Reference.Library.VisitLines.Cancel

open Provider.Synchronous (Eventually regular)
variable (s : Plan src p q)

def event (part : ByteView) (why : String) := Turn.mk part receiver (.fault why)

theorem Trigger.first_call (t : Trigger p q) (n : Nat) (head_ : views m data = part::tail) :
    walk p policy q (n+2) receiver data m = .ok ⟨[event part t.message],.fault t.message,m⟩ := by
  simp only [walk,head_,issue,t.invoke,bind,Except.bind,pure,Except.pure,event]

def blank (s : Plan src p q) (policy : RunPolicy) (fuel : Nat) (v : ByteView) (m : Memory) (log : List Turn) :=
  ∃ vals, Prefix (output v 0) vals ∧
    Eventually (s.binding.service policy fuel) p policy (Machine.frame q (inner v)) [] m log (.returned true vals) m log

def raised (s : Plan src p q) (policy : RunPolicy) (fuel : Nat) (v : ByteView) (m : Memory) (log : List Turn) :=
  ∃ part, (views m v).head? = some part ∧
    Eventually (s.binding.service policy fuel) p policy (Machine.frame q (inner v)) [] m log (.fault s.trigger.message) m
      (log ++ [event part s.trigger.message])

def ResultOf (s : Plan src p q) (policy : RunPolicy) (fuel : Nat) (v : ByteView) (m : Memory) (log : List Turn) :=
  if v.length = 0 then blank s policy fuel v m log else raised s policy fuel v m log

theorem Plan.blank (nil : v.length = 0) : blank s policy fuel v m log := by
  have scanned : walk p policy s.binding.proc fuel receiver v m = .ok ⟨[],.returned receiver (some 0),m⟩ := by
    rw [walk,empty.mpr nil]; rfl
  have supplied := s.binding.replies (log := log) scanned
  rw [List.append_nil] at supplied
  obtain ⟨slots,visible,ran⟩ := s.ordinary (a := some 0) (policy := policy) supplied
  exact ⟨slots,visible,regular s.binding.coherent ((ran _ _ _).mpr ⟨rfl,rfl,rfl⟩)⟩

theorem Plan.raised (ne : v.length ≠ 0) : raised s policy (n+2) v m log := by
  cases eq : views m v with
  | nil => exact (ne (empty.mp eq)).elim
  | cons part xs =>
    have direct := s.binding.serves (log := log) (s.trigger.first_call (policy := policy) n eq)
    have result_ := s.fault (policy := policy) direct
    exact ⟨part,by simp [eq],result_.replay s.binding.coherent⟩

theorem Plan.replay (d : ByteView) (m : Memory) (log : List Turn) : ResultOf s policy (n+2) d m log := by
  unfold ResultOf
  split
  · exact s.blank ‹_›
  · exact s.raised ‹_›

end Vive.Core.Reference.Library.VisitLines.Cancel
