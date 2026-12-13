-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.BytePool

namespace Vive.Surface.Frame

/-- Constant indices select one exact literal. Runtime indices share a packed pool. -/
structure ByteColumn where
  literal? : String → Option (String × Nat)
  pool : Thunk (Except String BytePool)

/-- Indexing returns a word, a floating value, or borrowed bytes. Row tables also name
    the table of endpoints used by iteration. -/
inductive TableKind where
  | word
  | rows (offsets : String)
  | floating (precision : IEEE.Precision)
  | bytes (column : ByteColumn)
  deriving Inhabited

abbrev Tables := Std.HashMap String TableKind

def TableKind.mapOffsets (f : String → String) : TableKind → TableKind
  | .rows n => .rows (f n)
  | k => k

/-- Template selectors resolve worker identities separately from the
    names visible to the caller. -/
structure TableScope where
  workers : Tables := {}
  privateOrigins : Std.HashMap String String := {}
  sites : Std.HashMap String Nat := {}

end Vive.Surface.Frame
