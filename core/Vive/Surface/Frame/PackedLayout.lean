-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout
import Vive.Surface.Syntax

namespace Vive.Surface.Frame

/-- The bytes carried by a packed field and its logical result. Floating
    fields transfer the encoding through the matching unsigned layout. -/
structure PackedLayout where
  raw : String
  bytes : Nat
  precision : Option IEEE.Precision

def PackedLayout.parse? (name : String) (selected := false) : Option PackedLayout := do
  let floating := name.startsWith "f"
  let raw := if floating then "u" ++ name.drop 1 else name
  let layout ← (Core.ByteLayout.parse (if selected then raw ++ "le" else raw)).toOption
  let precision ← if !floating then pure none else
    match layout.bytes with
    | 4 => pure (some IEEE.Precision.binary32)
    | 8 => pure (some IEEE.Precision.binary64)
    | _ => none
  return { raw, bytes := layout.bytes, precision }

def PackedLayout.valueType (format : PackedLayout) : String :=
  format.precision.elim "word" IEEE.Precision.spelling

def PackedLayout.access? : Expr → Option PackedLayout
  | .field _ tag => parse? tag.text
  | .call t #[_] => do
    let [_,width] := t.text.splitOn "." | none
    parse? width true
  | _ => none

end Vive.Surface.Frame
