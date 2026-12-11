-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Syntax
import Std.Data.HashMap.Lemmas

/-! The complete packed word API and its spelling theorem. -/

namespace Vive.Core.IR

private theorem by_spelling (op : LaneOp) : LaneOp.parse? op.spelling = some op := by
  apply Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true _)
  · decide
  · apply List.mem_map.mpr
    exact ⟨op, by cases op <;> simp [LaneOp.all], rfl⟩

theorem LaneOp.parse?_iff (name : String) (op : LaneOp) :
    LaneOp.parse? name = some op ↔ name = op.spelling := by
  constructor
  · intro found
    have hits : LaneOp.bySpelling.contains name := by
      rw [Std.HashMap.contains_eq_isSome_getElem?, ← LaneOp.parse?, found]
      rfl
    rw [LaneOp.bySpelling, Std.HashMap.contains_ofList] at hits
    simp only [List.contains_iff_mem, List.map_map, List.mem_map] at hits
    obtain ⟨o, _, key⟩ := hits
    change o.spelling = name at key
    subst name
    rw [by_spelling] at found
    cases found
    rfl
  · rintro rfl
    exact by_spelling op

end Vive.Core.IR
