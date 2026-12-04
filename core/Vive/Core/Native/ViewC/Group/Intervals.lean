-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Intervals.Program
import Vive.Core.Native.ViewC.Group.History

/-! Every caller of a selected helper contributes its live word
    values. The existing interprocedural interval solver validates
    a common bound at the actual position in the helper. -/
namespace Vive.Core.Native.ViewC.Group
open Vive.Compiler.Optimization
open Reference

abbrev Rows := Nat → Option Intervals.Row

def blank : Rows := fun _ => none

/-- Retain the program-wide table in the group, and one local
    table per prepared worker. Each delayed table is forced only
    when an instruction needs a contextual bound. -/
structure Entries (p : Checked) (name : String) where
  table : Thunk (Option Intervals.Table)
  correct : table.get = Intervals.Program.inputs p name (preserved p .unrestricted)

def entries (p : Checked) (name : String) : Entries p name :=
  ⟨Thunk.mk fun _ => Intervals.Program.inputs p name (preserved p .unrestricted),rfl⟩

structure Incoming (p : Checked) (name : String) (q : CheckedProc) where
  table : Thunk (Option (Option Intervals.Table))
  computed : table.get = Intervals.Program.localTable p name (preserved p .unrestricted) q

def Entries.forProc (e : Entries p name) (q : CheckedProc) : Incoming p name q :=
  ⟨Thunk.mk fun _ => Intervals.Program.localTable p name (preserved p .unrestricted) q e.table.get,by
    change Intervals.Program.localTable p name _ q e.table.get = _
    rw [e.correct]⟩

def incoming (p : Checked) (name : String) := (entries p name).forProc

def Incoming.rows (w : Incoming p name q) (pc : Nat) := w.table.get.bind (Intervals.atPC · pc)

theorem Incoming.correct (w : Incoming p name q) : w.rows = Intervals.Program.facts p name .unrestricted q := by
  funext pc
  rw [Incoming.rows,w.computed]
  rfl

def Accurate (rows : Rows) (p : Checked) (policy : RunPolicy) (q : CheckedProc) (start : Slots) :=
  ∀ {pc s fs}, StagedPath p policy q start pc s → rows pc = some fs → Intervals.Holds fs s

theorem Incoming.valid (context : Incoming p name q) (found : p.findProc? name = some first)
    (arrival : Provider.Arrival p policy (Assumptions.unrestricted.grant p) first initial q start) :
    Accurate context.rows p policy q start := by
  intro pc s fs history seen
  obtain ⟨_,eq,held⟩ := Intervals.Program.visit found arrival (history.transport anyResponse)
  rw [context.correct,eq] at seen
  cases seen
  exact held

def bounded (rows : Rows) (pc : Nat) (a : Arg) (cap : Nat) :=
  (rows pc).any fun fs => (Intervals.bound fs a).high.toNat < cap

def branch (rows : Rows) (pc : Nat) (cmp : Cmp) (a b : Arg) :=
  (rows pc).bind fun fs => Intervals.choose fs cmp a b

variable (valid : Accurate rows p policy q start) (trace : StagedPath p policy q start pc s)
include valid trace

theorem Accurate.bound (ok : bounded rows pc a cap) (read : readArg s a = .ok x) : x.toNat < cap := by
  cases h : rows pc with
  | none => simp [bounded,h] at ok
  | some fs =>
    have hi := ((valid trace h).read read).upper
    exact Nat.lt_of_le_of_lt hi (by simpa [bounded,h] using ok)

theorem Accurate.selected (ok : branch rows pc cmp a b = some take)
    (left : readArg s a = .ok x) (right : readArg s b = .ok y) : cmp.eval x y = take := by
  obtain ⟨_,h,fixed⟩ := Option.bind_eq_some.mp ok
  exact (valid trace h).choose fixed left right
end Vive.Core.Native.ViewC.Group
