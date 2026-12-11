-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Scheduled.Observation
import Vive.C.Sync.Joined.Command
import Vive.Core.Reference.Library.Dialogue.Scheduled.Probe

/-! Use the scheduled symbolic reader to traverse actual pure instructions up to the next method, comparison or fork. A method may overwrite the symbolic value naming its own result only after the previous use has ended. Retained private slots are part of the interpreted frame. -/
namespace Vive.C.Sync.Joined

open Core.Reference
open Library
open Scheduled (Note observe quiet)
open Interleaving.CallTree (Eval)
open Interleaving.Hosted (Driver)
open Dialogue.Scheduled (scan)

abbrev run (d : Driver σ) (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) (s : State) :=
  Eval observe d p s.policy (pt.at q (env s))

abbrev call (d : Driver σ) (p : Core.Checked) (q : Core.CheckedProc) (cells : Cells) (s : State) :=
  Eval observe d p s.policy (Machine.frame q ((env s).slots cells))

theorem begins (ok : VacantLocals q q.decl.locals.length) (ran : call d p q cells s xs tag slots) :
    run d p q (.first q cells) s xs tag slots := by
  simpa [run,Transfer.Point.first,Transfer.Point.at,(env s).enter _ ok,Machine.frame] using ran

private def clear (pt : Point) (dst pc : Nat) : Point := ⟨pc,pt.slots.set! dst .vacant⟩

private theorem forgotten {q : Core.CheckedProc} {pt : Point}
    (site : q.code[pt.pc]? = some (.step op y n)) (kind : op = .drop i ∨ op = .clear i)
    (path : run d p q pt s xs tag vals) : run d p q (clear pt i y) s xs tag vals := by
  have regular : Interleaving.CallTree.dataOnly op := by rcases kind with rfl|rfl <;> rfl
  obtain ⟨m,result,_,step,rfl,tail⟩ := path.effect site regular
  have shape : result.ok = true ∧ result.slots = ((env s).slots pt.slots).set! i none := by
    rcases kind with rfl|rfl <;> cases step
    case inl.value h => obtain ⟨_,_,eq⟩ := Core.Result.bind_ok h; cases eq; exact ⟨rfl,rfl⟩
    case inr.value h => cases h; exact ⟨rfl,rfl⟩
    all_goals first | contradiction | (rename_i impossible _; cases impossible)
  unfold run clear
  rw [shape.1,shape.2] at tail
  simp only [Transfer.Point.at,Adapter.Env.put]
  exact tail

private structure Cursor (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) where
  after_ : Point
  reaches : ∀ {σ : Type} {d : Driver σ} {s xs tag slots}, run d p q pt s xs tag slots → run d p q after_ s xs tag slots

private def continue_ (p : Core.Checked) (q : Core.CheckedProc) : (pt : Point) → Nat → Cursor p q pt
  | pt,0 => ⟨pt,id⟩
  | pt,n+1 =>
    let probe := scan (e := env) (p := p) {} q q.code.size pt.pc pt.slots
    let a : Cursor p q pt := ⟨⟨probe.pc,probe.slots⟩,fun path => probe.reaches quiet _ path⟩
    match site : q.code[a.after_.pc]? with
    | some (.step (.drop i) y _) =>
      let next := continue_ p q (clear a.after_ i y) n
      ⟨next.after_,fun ran => next.reaches (forgotten site (.inl rfl) (a.reaches ran))⟩
    | some (.step (.clear i) y _) =>
      let next := continue_ p q (clear a.after_ i y) n
      ⟨next.after_,fun ran => next.reaches (forgotten site (.inr rfl) (a.reaches ran))⟩
    | _ => a

def walk (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) : Point := (continue_ p q pt q.code.size).after_

theorem walked {p : Core.Checked} (ran : run d p q pt s xs tag slots) : run d p q (walk p q pt) s xs tag slots :=
  (continue_ p q pt q.code.size).reaches ran

abbrev Finish (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) (b : Bool) (out : Cells) :=
  Dialogue.Scheduled.Terminal env p (Adapter.site env q pt.pc pt.slots) b out

def finish? (p : Core.Checked) (q : Core.CheckedProc) (pt : Point) (tag : Bool) (out : Cells) :
    Option (PLift (Finish p q pt tag out)) :=
  (scan (e := env) (p := p) {} q q.code.size pt.pc pt.slots).exit? tag out

theorem finished (f : Finish p q pt b out) (ran : run d p q pt s xs tag slots) :
    xs = [] ∧ tag = b ∧ Prefix ((env s).slots out) slots := f quiet s ran

def Fresh (cmd : Command) (v : Cells) := ∀ c ∈ v, cmd.changed ≠ some c
instance : Decidable (Fresh cmd v) := by unfold Fresh; infer_instance

private theorem unchanged (cmd : Command) (x : Cell) (unused : cmd.changed ≠ some x) :
    (env (s.after cmd r)).value x = (env s).value x := by
  cases x with
  | vacant | saved _ => cases cmd <;> rfl
  | word v =>
    cases v with
    | lit _ => rfl
    | ref i => cases i; cases cmd <;> first | rfl | exact (unused rfl).elim
  | object obj => cases obj <;> cases cmd <;> first | rfl | exact (unused rfl).elim

theorem Fresh.same (ok : Fresh c frame) : (env (s.after c v)).slots frame = (env s).slots frame := by
  change frame.map _ = frame.map _
  apply Array.ext (by simp)
  intro i h _
  simp only [Array.getElem_map]
  have hi : i < frame.size := by simpa using h
  exact unchanged _ _ (ok _ (Array.getElem_mem hi))

end Vive.C.Sync.Joined
