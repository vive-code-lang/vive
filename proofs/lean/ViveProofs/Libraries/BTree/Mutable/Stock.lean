-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Map.Replace
import ViveProofs.Libraries.BTree.Mutable.History
import ViveProofs.Libraries.BTree.Mutable.Cursor.History

namespace ViveProofs.Libraries.BTree.Mutable

theorem History.available (h : History outer orig f p pol q w m v x s ds u out)
    (before : Insert.Available v) : Insert.Available u := by
  induction h with
  | nil => exact before
  | end_ _ _ _ ih => exact ih before
  | step _ live _ _ _ _ _ ih => exact ih (before.replace live _ _)

theorem Cursor.History.available (h : Cursor.History v r k f p pol q w m s n u t)
    (before : Insert.Available v) : Insert.Available u := by
  induction h with
  | nil => exact before
  | end_ _ _ _ ih => exact ih
  | step _ _ live _ _ _ ih => exact ih.replace live _ _

end ViveProofs.Libraries.BTree.Mutable
