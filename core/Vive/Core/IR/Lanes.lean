-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Syntax
import Std.Data.HashMap.Lemmas

/-! The complete packed word API and its spelling and width theorems. -/

namespace Vive.Core.IR

theorem LaneWidth.parse?_iff (s : String) (w : LaneWidth) :
    LaneWidth.parse? s = some w ↔ s = toString w.bits := by
  constructor
  · unfold LaneWidth.parse?
    split <;> intro h <;> cases h <;> rfl
  · rintro rfl
    cases w <;> rfl

theorem LaneWidth.ofBits?_iff (n : Nat) (w : LaneWidth) :
    LaneWidth.ofBits? n = some w ↔ n = w.bits := by
  constructor
  · unfold LaneWidth.ofBits?
    split <;> intro h <;> cases h <;> rfl
  · rintro rfl
    cases w <;> rfl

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
