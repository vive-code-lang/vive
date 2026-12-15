-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Project

/-! Definition locations survive the addition of procedure and slot scopes. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Projects.Globals
open Vive.Editor

def focus (i : Index) (n : String) := (i.globals[n]?).bind (·.location)

@[simp] theorem slots (i : Index) : focus (i.frameSlots p bounds source headerIndex).1 n = focus i n := by simp [focus]

theorem add (i : Index) (sel : k = n → sym.location = focus i n) : focus (i.add k sym) n = focus i n := by
  unfold focus at *
  by_cases same : k = n <;> simp [Index.add,Std.HashMap.getElem?_insert,same,sel]

private def ordered (i : Index) (ps : List Proc) :=
  (ps.filterMap i.fileFrame?).mergeSort (fun a b => b.2.range.start < a.2.range.start)

theorem file_frame (i : Index) (hit : i.fileFrame? q = some (p,s)) :
    i.globals[p.sourceName]? = some s ∧ i.files.getD p.origin p.origin = i.doc.path := by
  simp [Index.fileFrame?,guard,Option.bind_eq_some] at hit
  obtain ⟨_,read,⟨_,own⟩,rfl,rfl⟩ := hit
  exact ⟨read,own⟩

private theorem found (mem : (p,s) ∈ ordered i ps) : focus i p.sourceName = s.location := by
  unfold ordered at mem
  rw [List.mem_mergeSort,List.mem_filterMap] at mem
  obtain ⟨v,_,hit⟩ := mem
  simp [focus,(file_frame _ hit).1]

private theorem step (i : α) : (ForInStep.yield i).value = i := rfl

/-- Assigning body bounds and indexing frame-local slots leaves the
    location of every global definition intact. -/
theorem frames (i : Index) : focus (i.frames ps prefixes) n = focus i n := by
  unfold Index.frames
  index_loops
  change focus (forIn (ordered i ps) _ _ : Id (MProd Lean.Lsp.Range (MProd Index _))).run.2.1 n = _
  apply State.preserves (fun t : MProd Lean.Lsp.Range (MProd Index _) => focus t.2.1 n = focus i n) rfl
  rintro ⟨p,s⟩ mem ⟨bounds,prev,prior⟩ same
  have original := found mem
  change focus prev n = focus i n at same
  simp only [Id.run,step,slots]
  rw [add _ (fun h => by rw [same,←h,original])]
  exact same

end Projects.Globals

end ViveProofs.Diagnostics.Editor
