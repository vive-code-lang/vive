-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Balance
import ViveProofs.Scheduling.Scope.Pending
import ViveProofs.Effects.Generation.Relations

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration (Problem Solve)
open Effects.Generation (Relates)

def owed (s : Problem) (name : String) := if s.pending.contains name then 1 else 0

theorem owed_eq (same : Scope.Same s.pending t.pending) : owed s = owed t := by
  funext n
  have eq := same n
  simp only [Std.HashSet.mem_iff_contains] at eq
  simp only [owed,eq]

theorem owed_empty (h : s.pending.isEmpty) : owed s = empty := by
  funext n
  simp [owed,Std.HashSet.contains_of_isEmpty h]

def depth (s : Problem) := (s.inside,s.taskDepth)

def accessible (s : Problem) := (depth s).1 = (depth s).2

def entered (s : Problem) := (depth s).2 ≤ (depth s).1

structure Frame (keep : Bool) (s t : Problem) : Prop where
  depth : depth s = depth t
  names : keep = true → s.scope = t.scope

theorem Frame.refl : Frame keep s s := ⟨rfl,fun _ => rfl⟩

theorem Frame.trans (h : Frame keep s t) (k : Frame keep t u) : Frame keep s u :=
  ⟨h.depth.trans k.depth,fun keep_ => (h.names keep_).trans (k.names keep_)⟩

theorem Frame.access (h : Frame keep s t) : accessible s = accessible t := by unfold accessible; rw [h.depth]

theorem Frame.inside (h : Frame keep s t) : entered s = entered t := by unfold entered; rw [h.depth]

structure Follows (keep : Bool) (paths : Paths) (s t : Problem) : Prop where
  frame : Frame keep s t
  history : entered s → Balanced (accessible s) paths (owed s) (owed t)

theorem Follows.copy (d : depth s = depth t) (names : s.scope = t.scope) (pending : owed s = owed t) :
    Follows keep idle s t := ⟨⟨d,fun _ => names⟩,fun _ => pending ▸ Balanced.idle⟩

theorem Follows.changes (d : depth s = depth t) (pending : owed s = owed t) :
    Follows false idle s t := ⟨⟨d,by simp⟩,fun _ => pending ▸ Balanced.idle⟩

theorem Follows.forget (h : Follows keep p s t) : Follows false p s t := ⟨⟨h.frame.depth,by simp⟩,h.history⟩

theorem Follows.followed (h : Follows keep p s t) (k : Follows keep q t u) : Follows keep (followed p q) s u := by
  refine ⟨h.frame.trans k.frame,fun fit => ?_⟩
  exact (h.history fit).followed (h.frame.access.symm ▸ k.history (h.frame.inside ▸ fit))

instance : Std.Refl (Follows keep idle) := ⟨fun _ => .copy rfl rfl rfl⟩
instance : Trans (Follows keep idle) (Follows keep idle) (Follows keep idle) :=
  ⟨fun h k => by simpa using h.followed k⟩

abbrev Checks (p : Paths) (action : Solve α) (keep := true) := Relates (Follows keep p) action
abbrev Still (action : Solve α) (keep := true) := Checks idle action keep

/-- An ordinary path reaches its next statement only when the
    solver left the earlier statement open to continuation. -/
def Flow (s t : Problem) (p : Paths) (terminal : Bool) :=
  Follows false p s t ∧ (continues p → terminal = false)

def Controls (p : Paths) (action : Solve Bool) :=
  ∀ s t terminal, Parser.Reads action s terminal t → Flow s t p terminal

end ViveProofs.Scheduling.Scope.Usage
