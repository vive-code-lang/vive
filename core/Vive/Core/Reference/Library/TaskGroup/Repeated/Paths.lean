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
  indexAt : Option Nat

/-- A countdown keeps the remaining count. An indexed loop keeps
    the captured limit and ascending cursor in separate slots. -/
def Layout.place (l : Layout) (base : Array α) (n i total : α) :=
  match l.indexAt with
  | none => base.set! l.countAt n
  | some j => (base.set! l.countAt total).set! j i

def Layout.state (l : Layout) (x n i total : Num) : Cells :=
  let base := (((Template.privateSlots l.size).set! 0 .vacant).set! 1 .vacant).set! 2 .vacant
  l.place (base.set! l.wordAt (.word x)) (.word n) (.word i) (.word total)

def Layout.inst (l : Layout) (x n i total : UInt64) (saved : Slots) : Slots :=
  let base := (((savedSlots l.size saved).set! 0 none).set! 1 none).set! 2 none
  l.place (base.set! l.wordAt (word x)) (word n) (word i) (word total)

def Layout.here (l : Layout) (q : CheckedProc) (phase : Phase) :=
  site (env (phase := phase)) q l.pc (l.state current count index limit)

theorem Layout.interpret (l : Layout) (s : Case phase) (x n i total : Num) (saved : Slots) :
    ((env s).withSaved saved).slots (l.state x n i total) =
      l.inst (apply x s.x s.n s.i) (apply n s.x s.n s.i) (apply i s.x s.n s.i) (apply total s.x s.n s.i) saved := by
  unfold state inst place
  cases l.indexAt <;> simp only [Adapter.Env.put,Adapter.Env.privateSlots]
  · cases x <;> cases n <;> rfl
  · cases x <;> cases i <;> cases total <;> rfl

theorem Layout.present (l : Layout) (s : Case phase) :
    (env s).slots (l.state current count index limit) = l.inst s.x s.n s.i (s.i+s.n) s.saved :=
  l.interpret s current count index limit s.saved

structure Plan (p : Checked) (q : CheckedProc) where
  layout : Layout
  step : Num
  empty : Completion (env (phase := .skip)) p (entry env q input) 0 true (output current) 0
  enter : Landing (env (phase := .start)) p q (entry env q input) 0 layout.pc (layout.state current count (.lit 0) count) 0
  next : Landing (env (phase := .more)) p q (layout.here q .more) 0 layout.pc (layout.state step previous nextIndex limit) 0
  last : Completion (env (phase := .finish)) p (layout.here q .finish) 0 true (output step) 0

private def plan? (p : Checked) (q : CheckedProc) (l : Layout)
    (enter : Adapter.Segment (env (phase := .start)) p q (entry env q input) 0 l.pc) : Option (Plan p q) := do
  let zero ← (reader p .skip).summarize? q input 0
  let body := l.state current count index limit
  let next ← (reader p .more).segment? q l.pc l.pc body (again := true)
  let step ← next.out.number? (.reg l.wordAt)
  let last ← (reader p .finish).from? q l.pc body 0
  return ⟨l,step,←zero.finish? true (output current),←enter.land? (l.state current count (.lit 0) count),
    ←next.land? (l.state step previous nextIndex limit),←last.finish? true (output step)⟩

private def entry? : Instr → Option (Nat × Nat × Option Nat)
  | .step (.cmp .eq (.reg counter) (.lit 0)) _ pc => some (pc,counter,none)
  | .step (.cmp .lt (.reg i) (.reg stop)) pc _ => some (pc,stop,some i)
  | _ => none

def select? (p : Checked) (q : CheckedProc) : Option (Plan p q) := do
  for ins in q.code do
    if let some (pc,counter,pos) := entry? ins then
      if let some enter := (reader p .start).prelude? q pc input then
        for slot in [:enter.out.size] do
          if enter.out[slot]! = .word current then
            if let some plan := plan? p q ⟨enter.out.size,pc,slot,counter,pos⟩ enter then return plan
  none

end Vive.Core.Reference.Library.TaskGroup.Repeated
