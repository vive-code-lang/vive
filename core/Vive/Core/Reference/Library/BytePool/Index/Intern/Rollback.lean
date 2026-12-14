-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Index.Intern.Laws

/-! Removing a newly staged resident restores the exact backing
    after reservation. No probe-chain repair is necessary. -/
namespace Vive.Core.Reference.Library.BytePool.Index.Intern
open WordMap

private theorem undo (t : Table Spelling) (i : Nat) (y : Pair)
    (inside : i<t.width) (vacant : t.at? i=none) : (t.put i (some y)).put i none=t := by
  have lt : i<t.cells.size := inside
  have empty : t.cells[i]?=some none := by
    unfold Table.at? at vacant
    rw [getElem?_pos t.cells i lt] at vacant ⊢
    exact congrArg some vacant
  change Table.mk ((t.cells.setIfInBounds i (some y)).setIfInBounds i none)=Table.mk t.cells
  rw [Array.setIfInBounds_setIfInBounds]
  congr 1
  apply Array.ext_getElem?
  intro j
  by_cases same : i=j
  · subst j;rw [Array.getElem?_setIfInBounds_self_of_lt lt,empty]
  · simp [same]

namespace Input
variable (x : Input)
def at_ := x.write.next.cursor x.toRequest.key
theorem gap (ok : x.placed) : x.at_<x.write.next.width ∧ x.write.next.at? x.at_=none := by
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp ok
  let k := x.toRequest.key
  have v : x.write.next.Valid := x.write.prepared.1
  have absent : x.t.get k=none := by
    change (!((x.t.get k).isSome))=true at no
    cases e:x.t.get k <;>simp_all
  refine ⟨v.cursor_lt (x.write.accepts yes).nz k,?_⟩
  change x.write.next.at? (x.write.next.cursor k)=none
  rw [v.terminal,show x.write.next.get k=x.t.get k from x.write.prepared.2.2 k,absent];rfl

theorem rollback (ok : x.placed) : x.write.written.put x.at_ none=x.write.next :=
  undo _ _ _ (x.gap ok).1 (x.gap ok).2
theorem occupied (ok : x.placed) : x.write.written.at? x.at_=some x.write.item :=
  Table.put_hit (x.gap ok).1
end Input
end Vive.Core.Reference.Library.BytePool.Index.Intern
