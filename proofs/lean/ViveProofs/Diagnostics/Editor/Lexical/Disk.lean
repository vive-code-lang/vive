-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Lexical.Event
import ViveProofs.Parser.Capture.Index

/-! Each freshness-table entry matches the physical original of its own lexical input. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Lexical
open Vive.Analysis.IOOrder (Fallible)

open Vive.Surface ModuleGraph.Traversal
open ViveProofs.Parser.Capture (paths)

abbrev Table := Std.HashMap String String

/-- The freshness table contains only physical originals, and
    exactly the original reported by the reader for each unit. -/
structure Backing (r : Reader Fallible) (us : Array UnitSource) (disk : Table) : Prop where
  absent : ∀ key, key ∉ paths us → disk[key]? = none
  original : ∀ u ∈ us, ∃ h : Input r u, disk[u.path]? = h.doc.original

theorem Backing.empty : Backing r #[] ∅ := ⟨by simp,by simp⟩

private def record (disk : Table) (key : String) (v : Option String) := v.elim disk (disk.insert key)

private theorem present {disk : Table} {key : String} (miss : disk[key]? = none) :
    (record disk key val)[key]? = val := by cases val <;> simp [record,miss]

private theorem other {key name : String} (separate : name ≠ key) :
    (record disk name val)[key]? = disk[key]? := by cases val <;> simp [record,Std.HashMap.getElem?_insert,separate]

private theorem diff {us : Array UnitSource} (miss : k ∉ paths us) (old : u ∈ us) : k ≠ u.path := by
  intro e
  exact miss (List.mem_map.mpr ⟨u,Array.mem_toList.mpr old,e.symm⟩)

theorem Backing.add (h : Backing r us disk) (s : Input r unit) (miss : unit.path ∉ paths us) :
    Backing r (us.push unit) (record disk unit.path s.doc.original) := by
  constructor
  · intro k unseen
    have prior : k ∉ paths us ∧ k ≠ unit.path := by simpa [paths] using unseen
    rw [other prior.2.symm]
    exact h.absent k prior.1
  · intro u mem
    rcases Array.mem_push.mp mem with old|rfl
    · rw [other (diff miss old)]
      exact h.original _ old
    · exact ⟨s,present (h.absent _ miss)⟩

end Lexical

end ViveProofs.Diagnostics.Editor
