-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Scan.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Scan

/-- The rightmost comparison supplies the missing upper bound when
    the lower-bound search reaches the end of the shorter prefix. -/
theorem choose {v : Arena} {x : Needle v} {t : Node v a l h} (live : 0 < t.count)
    (trace : Locate.Trace t x.needle (t.count-1) j b i slot) (range : linear x t j) :
    Choice x t b i slot := by
  induction trace with
  | past => exact .child (by omega) (Window.boundary range (by omega) (by omega))
  | above bound cmp => exact .child (by omega) (Window.lowerChild range (by omega) cmp)
  | tied bound cmp => exact .found (by omega) (x.toLookup.hit (t.points (by omega)).rank cmp)
  | skip bound cmp _ ih => exact ih (Window.next_ range (by omega) cmp)

end Scan

end Entry

end ViveProofs.Libraries.BTree
