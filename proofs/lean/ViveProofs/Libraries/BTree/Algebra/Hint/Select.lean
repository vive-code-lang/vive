-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Hint.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Hint

private def chain (tag : UInt64) :=
  if tag = 0 then 5 else
  if tag = 1 then 11 else
  if tag = 2 then 17 else
  if tag = 6 then 17 else
  if tag = 3 then 23 else
  if tag = 4 then 28 else
  if tag = 5 then 32 else
  if tag = 7 then 36 else
  if tag = 8 then 41 else
  if tag = 9 then 41 else
  if tag = 10 then 45 else 48

def destination (x : Mode) := if x.word < 11 then chain x.word else 48

private theorem stage (site : q.code[i]? = some (.step (.cmp .eq (.reg 7) (.lit k)) yes pc))
    (later_ : PC p pol q t m s j out → PC p pol q t m s pc out) :
    PC p pol q t m s (if s.mode.word = k then yes else j) out → PC p pol q t m s i out := by
  intro go
  refine At.eq site s.mode.word rfl ?_ ?_
  · intro h;simpa only [h,↓reduceIte] using go
  · intro h
    apply later_
    simpa only [h,↓reduceIte] using go

private theorem choices (g : Layout q) :
    PC p pol q t m s (chain s.mode.word) out → PC p pol q t m s 4 out := by
  unfold chain
  apply stage (g.site 4)
  apply stage (g.site 10)
  apply stage (g.site 15)
  apply stage (g.site 16)
  apply stage (g.site 22)
  apply stage (g.site 27)
  apply stage (g.site 31)
  apply stage (g.site 35)
  apply stage (g.site 39)
  apply stage (g.site 40)
  apply stage (g.site 44)
  exact id

theorem select (g : Layout q) (go : PC p pol q t m s (destination s.mode) out) : PC p pol q t m s 3 out := by
  refine At.branch (g.site 3) (s.mode.word < 11) rfl ?_ ?_
  · intro h
    apply choices g
    simpa only [destination,h,↓reduceIte] using go
  · intro h
    simpa only [destination,h,↓reduceIte] using go

end Hint

end Algebra

end ViveProofs.Libraries.BTree
