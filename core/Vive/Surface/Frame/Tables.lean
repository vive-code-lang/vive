-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Format
import Vive.Core.ByteLayout

namespace Vive.Surface.Frame

structure BytePool where
  size : Nat
  layout : Core.ByteLayout
  offsets : String
  payload : String

/-- Indexing returns a word, a floating value, or borrowed bytes. Row tables also name
    the table of endpoints used by iteration. -/
inductive TableKind where
  | word
  | rows (offsets : String)
  | floating (precision : IEEE.Precision)
  | bytes (pool : Thunk (Except String BytePool))
  deriving Inhabited

abbrev Tables := Std.HashMap String TableKind

end Vive.Surface.Frame
