-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Scan.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Scan

/-- Search the whole node or the prefix below an already tested separator. -/
theorem choose {v : Arena} {x : Needle v} {t : Node v a l h} (fits : limit ≤ t.count)
    (trace : Locate.Trace t x.needle limit j i slot) (range : span x t j limit) :
    Choice x t i slot := by
  induction trace with
  | past => exact .child fits range
  | above live cmp => exact .child (by omega) (Window.stayLeft range (by omega) cmp)
  | tied live cmp => exact .found (by omega) (x.toLookup.hit (t.points (by omega)).rank cmp)
  | skip live cmp _ ih => exact ih (Window.moveRight range (by omega) cmp)

end Scan

end Entry

end ViveProofs.Libraries.BTree
