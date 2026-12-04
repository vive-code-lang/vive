-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Stream
import ViveProofs.Diagnostics.Editor.Navigation.Name

/-! Each candidate part follows the proc keyword and is an actual token of the live text. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token)
open Position (Before Spelling)

private theorem next_line (d : Document) (row : Nat) (mem : t ∈ rows d row) : ∃ n, row < n ∧ t ∈ d.row n := by
  rw [←first] at mem
  by_cases h : row < d.rows.size
  · rcases List.mem_append.mp mem with here|later
    · exact ⟨_,by omega,Array.mem_toList.mp here⟩
    obtain ⟨n,high,member⟩ := next_line d (row+1) later
    exact ⟨n,by omega,member⟩
  rw [empty (Nat.le_of_not_gt h)] at mem
  cases mem
termination_by d.rows.size-row

private theorem beyond {xs : List Token} (order : xs.Pairwise Before) (read : xs[i]? = some kw) (mem : t ∈ xs.drop (i+1)) : Before kw t := by
  have front : kw ∈ xs.take (i+1) := List.mem_of_getElem? (i := i) (by rwa [List.getElem?_take_of_succ])
  have sorted : (xs.take (i+1) ++ xs.drop (i+1)).Pairwise Before := by simpa using order
  exact (List.pairwise_append.mp sorted).2.2 _ front _ mem

theorem scanned {kw t : Token} (positive : 0 < n) (command : ((Document.parse path text).row n)[i]? = some kw)
    (later : t ∈ rest (Document.parse path text) (n-1) (i+1)) : Nonempty (Spelling text t) ∧ Before kw t := by
  unfold rest at later
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at later
  have start := Position.parsed path text n positive
  rcases List.mem_append.mp later with own|tail
  · exact ⟨(start.source t (Array.mem_toList.mp (List.mem_of_mem_drop own))).1,beyond start.sorted (by simpa using command) own⟩
  obtain ⟨m,hi,mem⟩ := next_line _ _ tail
  have line := (start.source _ (Array.mem_of_getElem? command)).2
  obtain ⟨src,row⟩ := (Position.parsed path text m (by omega)).source _ mem
  exact ⟨src,.inl (show kw.line < t.line by omega)⟩

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
