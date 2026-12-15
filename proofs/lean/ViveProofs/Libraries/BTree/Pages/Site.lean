-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Border

namespace ViveProofs.Libraries.BTree.Pages
open Resident.Stable (Indices)

/-- Position of the parent separator and the pages to its left and right. -/
structure Site where
  parent : Nat
  pos : Nat
  left : Nat
  right : Nat

namespace Site

def point (x : Site) := x.parent+x.pos
def slot (x : Site) (w : Indices) := w.map (x.point+1)
def first (x : Site) (w : Indices) := w.map (x.right+10)
structure Room (x : Site) (w : Indices) : Prop where
  width : w.size < UInt64.size
  root : Extent w x.parent
  left : Extent w x.left
  right : Extent w x.right
  pl : x.parent ≠ x.left
  pr : x.parent ≠ x.right
  lr : x.left ≠ x.right
  low : x.pos < w.map x.parent
  bound : w.map x.parent ≤ 9

end Site

end ViveProofs.Libraries.BTree.Pages
