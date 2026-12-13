-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Direction.Code

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Direction

theorem Layout.site (g : Layout p q projection) (back : Bool) (i : Nat) (small : i < 6 := by decide) :
    q.code[first back+i]? = (scanCode g.cmp.name back)[i]? := by
  have span : ((code g.cmp.name).drop (first back)).take 6 = scanCode g.cmp.name back := by
    cases back <;> rfl
  rw [g.body.site, ← List.getElem?_drop, ← span, List.getElem?_take, if_pos small]

theorem finish {v : Rows} (g : Layout p q v.plan) {c : Class} (answer : Matches v c) (s : Bank) :
    PC p pol q (endPC c) m (base v s) (result v m) := by
  have write : q.code[endPC c]? = some (.step (.set 1 (.lit c.word)) (endPC c+1) (endPC c+1)) := by
    cases c
    · exact g.body.site 20
    · exact g.body.site 22
    · exact g.body.site 24
  have ret_ : q.code[endPC c+1]? = some (.ret true) := by
    cases c
    · exact g.body.site 21
    · exact g.body.site 23
    · exact g.body.site 25
  refine At.set write c.word rfl ?_
  exact At.finish ret_ (args v (some c)) rfl ⟨c,rfl,rfl,rfl,answer⟩

end Direction

end ViveProofs.Libraries.Resident.KeySort
