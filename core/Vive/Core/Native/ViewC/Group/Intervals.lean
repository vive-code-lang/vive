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

/-- An empty row gives no bounds. An absent row cannot be reached. -/
def blank : Rows := fun _ => some []

abbrev Incoming (p : Checked) (name : String) := Intervals.Program.Incoming p name .unrestricted

def Incoming.rows (w : Incoming p name q) (pc : Nat) := w.table.get.bind (Intervals.atPC · pc)

theorem Incoming.correct (w : Incoming p name q) : w.rows = Intervals.Program.facts p name .unrestricted q := by
  funext pc
  rw [Incoming.rows,w.computed]
  rfl

def Accurate (rows : Rows) (p : Checked) (policy : RunPolicy) (q : CheckedProc) (start : Slots) :=
  ∀ {pc s}, StagedPath p policy q start pc s → ∃ fs, rows pc = some fs ∧ Intervals.Holds fs s

theorem blank_accurate : Accurate blank p policy q start := by
  intro _ _ _
  exact ⟨[],rfl,by simp [Intervals.Holds]⟩

theorem Incoming.valid (context : Incoming p name q) (found : p.findProc? name = some first)
    (arrival : Provider.Arrival p policy (Assumptions.unrestricted.grant p) first initial q start) :
    Accurate context.rows p policy q start := by
  intro pc s history
  rw [context.correct]
  exact Intervals.Program.visit found arrival (history.transport anyResponse)

def bounded (rows : Rows) (pc : Nat) (a : Arg) (cap : Nat) :=
  (rows pc).any fun fs => (Intervals.bound fs a).high.toNat < cap

@[macro_inline] def branch (rows : Rows) (pc : Nat) (cmp : Cmp) (a b : Arg) (absent : Option Bool := none) :=
  match rows pc with
  | some fs => Intervals.choose fs cmp a b
  | none => absent

variable (valid : Accurate rows p policy q start) (trace : StagedPath p policy q start pc s)
include valid trace

theorem Accurate.bound (ok : bounded rows pc a cap) (read : readArg s a = .ok x) : x.toNat < cap := by
  obtain ⟨_,hit,held⟩ := valid trace
  exact Nat.lt_of_le_of_lt (held.read read).upper (by simpa [bounded,hit] using ok)

theorem Accurate.selected (ok : branch rows pc cmp a b absent = some take)
    (left : readArg s a = .ok x) (right : readArg s b = .ok y) : cmp.eval x y = take := by
  obtain ⟨_,hit,held⟩ := valid trace
  exact held.choose (by simpa [branch,hit] using ok) left right
end Vive.Core.Native.ViewC.Group
