-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Project

/-! Definition locations survive the addition of physical body scopes, slots and checked scalar locals. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

def focus (i : Index) (n : String) := (i.globals[n]?).bind (·.location)

@[simp] theorem slots (i : Index) : focus (i.frameSlots p bounds) n = focus i n := by simp [focus]

@[simp] theorem locals (i : Index) : focus (i.scalarLocals fs) n = focus i n := by simp [focus]

@[simp] theorem body (i : Index) : focus (i.noteBody raw) n = focus i n := by
  unfold Index.noteBody; repeat' first | rfl | split

theorem add (i : Index) (sel : k = n → sym.location = focus i n) : focus (i.add k sym) n = focus i n := by
  unfold focus at *
  by_cases same : k = n <;> simp [Index.add,Std.HashMap.getElem?_insert,same,sel]

private def existing (i : Index) (p : Proc) : Option (Proc × Symbol) := do
  let s ← i.globals[p.sourceName]?
  guard (s.location.any (·.uri == i.doc.uri))
  pure (p,s)

private def ordered (i : Index) (ps : List Proc) :=
  (ps.filterMap (existing i)).mergeSort (fun a b => b.2.range.start < a.2.range.start)

private theorem found (mem : (p,s) ∈ ordered i ps) : focus i p.sourceName = s.location := by
  unfold ordered at mem
  rw [List.mem_mergeSort,List.mem_filterMap] at mem
  obtain ⟨v,_,hit⟩ := mem
  simp [existing,guard,Option.bind_eq_some] at hit
  obtain ⟨_,read,_,rfl,rfl⟩ := hit
  simp [focus,read]

private theorem step (i : MProd Index Lean.Lsp.Position) : (ForInStep.yield i).value = i := rfl

/-- Assigning body bounds and indexing frame-local slots leaves the
    location of every global definition intact. -/
theorem frames (i : Index) : focus (i.frames ps) n = focus i n := by
  unfold Index.frames
  index_loops
  change focus (forIn (ordered i ps) _ _ : Id (MProd Index Lean.Lsp.Position)).run.1 n = _
  apply State.preserves (fun t : MProd Index Lean.Lsp.Position => focus t.1 n = focus i n) rfl
  rintro ⟨p,s⟩ mem ⟨prev,stop⟩ same
  have original := found mem
  change focus prev n = focus i n at same
  simp only [Id.run]
  split <;> simp only [step,slots]
  · exact same
  rw [add _ (fun h => by rw [same,←h,original])]
  exact same

end Projects.Globals

end ViveProofs.Diagnostics.Editor
