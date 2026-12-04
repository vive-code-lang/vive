-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Grouped

/-! The lexer stream is the concatenation of the editor buckets and the only omitted token is its terminal marker. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token lexFrame)
open Position (Before)

theorem sorted (lexed : lexFrame path text 1 = .ok ts) : (real ts.toList).Pairwise Before :=
  (Position.lexFrame_order lexed).tokens.filter _

theorem row_range (lexed : lexFrame path text 1 = .ok ts) (mem : t ∈ real ts.toList) :
    0 < t.line ∧ t.line ≤ (Document.parse path text).map.positions.size := by
  obtain ⟨s⟩ := real_token lexed mem
  have line := s.line
  have within := s.stored (path := path)
  omega

theorem bucket (lexed : lexFrame path text 1 = .ok ts) (pos : 0 < n) (valid : n ≤ (Document.parse path text).map.positions.size) :
    ((Document.parse path text).row n).toList = onLine (real ts.toList) n := by
  rw [Position.lexed lexed (by omega)]
  unfold onLine real
  rw [List.filter_filter]
  apply List.filter_congr
  intro t mem
  by_cases live : t.text = "<eof>"
  · simp [Position.pick,live]
  have ok := row_range lexed (t := t) (List.mem_filter.mpr ⟨mem,by simp [live]⟩)
  by_cases same : t.line = n
  · simp [Position.pick,same]
  apply Bool.eq_iff_iff.mpr
  simp [Position.pick,same,show t.line-1 ≠ n-1 by omega]

/-- All rows strictly after a point reconstruct the corresponding
    suffix of the original lexer stream in token order. -/
theorem ordered_rows (lexed : lexFrame path text 1 = .ok ts) (row : Nat) :
    rows (Document.parse path text) row = below (real ts.toList) row := by
  by_cases h : row < (Document.parse path text).map.positions.size
  · rw [←first,rest,List.drop_zero,bucket lexed (by omega) (by omega),ordered_rows lexed (row+1),group (sorted lexed) row]
  rw [←first,empty (by rw [Position.extent_eq lexed];omega)]
  symm
  apply List.filter_eq_nil_iff.mpr
  intro t mem
  have := row_range lexed mem
  simp;omega
termination_by (Document.parse path text).map.positions.size-row

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
