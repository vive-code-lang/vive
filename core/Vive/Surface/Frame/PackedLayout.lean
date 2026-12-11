-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout
import Vive.Surface.Syntax.Tree

namespace Vive.Surface.Frame

/-- The bytes carried by a packed field and its logical result. Floating
    fields transfer the encoding through the matching unsigned layout. -/
structure PackedLayout where
  raw : String
  bytes : Nat
  precision : Option IEEE.Precision

def PackedLayout.ofFormat (format : Core.PackedFormat) (selected := false) : PackedLayout :=
  let raw := format.layout.spelling
  { raw := if selected then raw.dropRight 2 else raw, bytes := format.layout.bytes, precision := format.precision }

def PackedLayout.parse? (name : String) (selected := false) : Option PackedLayout := do
  let format ← Core.PackedFormat.scalar? (if selected then name ++ "le" else name)
  return ofFormat format selected

def PackedLayout.valueType (format : PackedLayout) : String :=
  format.precision.elim "word" IEEE.Precision.spelling

def PackedLayout.access? : Expr → Option PackedLayout
  | .field _ tag => parse? tag.text
  | .call t #[_] => do
    let [_,width] := t.text.splitOn "." | none
    parse? width true
  | _ => none

end Vive.Surface.Frame
