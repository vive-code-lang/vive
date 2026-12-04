-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Hint.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Hint

def destination (x : Mode) :=
  let tag := x.word
  if tag = 7 then 37 else
  if tag = 8 then 34 else
  if tag = 9 then 34 else
  if tag = 0 then 11 else
  if tag = 1 then 16 else
  if tag = 2 then 19 else
  if tag = 3 then 13 else
  if tag = 4 then 23 else
  if tag = 5 then 26 else
  if tag = 6 then 19 else 29

private theorem stage (site : q.code[i]? = some (.step (.cmp .eq (.reg 7) (.lit k)) yes pc))
    (later_ : PC p pol q t m s j out → PC p pol q t m s pc out) :
    PC p pol q t m s (if s.mode.word = k then yes else j) out → PC p pol q t m s i out := by
  intro go
  refine At.eq site s.mode.word rfl ?_ ?_
  · intro h;simpa only [h,↓reduceIte] using go
  · intro h
    apply later_
    simpa only [h,↓reduceIte] using go

theorem select (g : Layout q) :
    PC p pol q t m s (destination s.mode) out → PC p pol q t m s 1 out := by
  unfold destination
  apply stage (g.site 1)
  apply stage (g.site 2)
  apply stage (g.site 3)
  apply stage (g.site 4)
  apply stage (g.site 5)
  apply stage (g.site 6)
  apply stage (g.site 7)
  apply stage (g.site 8)
  apply stage (g.site 9)
  apply stage (g.site 10)
  exact id

end Hint

end Algebra

end ViveProofs.Libraries.BTree
