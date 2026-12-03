-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Format

namespace Vive.Surface.Frame

/-- Indexing returns a word or a floating value. Row tables also name
    the table of endpoints used by iteration. -/
inductive TableKind where
  | word
  | rows (offsets : String)
  | floating (precision : IEEE.Precision)
  deriving Inhabited

abbrev Tables := Std.HashMap String TableKind

end Vive.Surface.Frame
