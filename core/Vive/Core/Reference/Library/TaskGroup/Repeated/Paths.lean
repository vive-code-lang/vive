-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Repeated.Reader

/-! A zero-count return, a positive prelude, an entire
    backedge and a last iteration must agree on the current
    word, counter and public slots. Private slots are saved
    across each backedge. -/
namespace Vive.Core.Reference.Library.TaskGroup.Repeated

open Adapter (Template Landing Completion site entry savedSlots)

structure Layout where
  size : Nat
  pc : Nat
  wordAt : Nat
  countAt : Nat

def Layout.state (l : Layout) (x n : Num) : Cells :=
  let base := (((Template.privateSlots l.size).set! 0 .vacant).set! 1 .vacant).set! 2 .vacant
  (base.set! l.wordAt (.word x)).set! l.countAt (.word n)

def Layout.inst (l : Layout) (x n : UInt64) (saved : Slots) : Slots :=
  let base := (((savedSlots l.size saved).set! 0 none).set! 1 none).set! 2 none
  (base.set! l.wordAt (word x)).set! l.countAt (word n)

def Layout.here (l : Layout) (q : CheckedProc) (phase : Phase) :=
  site (env (phase := phase)) q l.pc (l.state current count)

theorem Layout.interpret (l : Layout) (s : Case phase) (x n : Num) (saved : Slots) :
    ((env s).withSaved saved).slots (l.state x n) = l.inst (apply x s.x s.n) (apply n s.x s.n) saved := by
  simp only [state,inst,Adapter.Env.put,Adapter.Env.privateSlots]
  cases x <;> cases n <;> rfl

theorem Layout.present (l : Layout) (s : Case phase) :
    (env s).slots (l.state current count) = l.inst s.x s.n s.saved := l.interpret s current count s.saved

structure Plan (p : Checked) (q : CheckedProc) where
  layout : Layout
  step : Num
  empty : Completion (env (phase := .skip)) p (entry env q input) 0 true (output current) 0
  enter : Landing (env (phase := .start)) p q (entry env q input) 0 layout.pc (layout.state current count) 0
  next : Landing (env (phase := .more)) p q (layout.here q .more) 0 layout.pc (layout.state step previous) 0
  last : Completion (env (phase := .finish)) p (layout.here q .finish) 0 true (output step) 0

private def plan? (p : Checked) (q : CheckedProc) (l : Layout)
    (enter : Adapter.Segment (env (phase := .start)) p q (entry env q input) 0 l.pc) : Option (Plan p q) := do
  let zero ← (reader p .skip).summarize? q input 0
  let body := l.state current count
  let next ← (reader p .more).segment? q l.pc l.pc body (again := true)
  let step ← next.out.number? (.reg l.wordAt)
  let last ← (reader p .finish).from? q l.pc body 0
  return ⟨l,step,←zero.finish? true (output current),←enter.land? body,
    ←next.land? (l.state step previous),←last.finish? true (output step)⟩

def select? (p : Checked) (q : CheckedProc) : Option (Plan p q) := do
  for ins in q.code do
    if let .step (.cmp .eq (.reg counter) (.lit 0)) _ pc := ins then
      if let some enter := (reader p .start).prelude? q pc input then
        for slot in [:enter.out.size] do
          if enter.out[slot]! = .word current then
            if let some plan := plan? p q ⟨enter.out.size,pc,slot,counter⟩ enter then return plan
  none

end Vive.Core.Reference.Library.TaskGroup.Repeated
