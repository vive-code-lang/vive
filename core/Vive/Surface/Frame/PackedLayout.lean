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

structure OrderedField where
  source : Expr
  tag : Token
  layout : PackedLayout
  order : Expr

/-- Qualified names and selectors after a subscript denote the same
    ordered field. Keep the receiver and selector separate until evaluation. -/
def orderedField? (e : Expr) : Option OrderedField := do
  let .call t args := e | none
  if let #[src,order] := args then
    let width ← t.indexedMethod?
    return ⟨src,{t with text := width},← PackedLayout.parse? width true,order⟩
  let #[order] := args | none
  let root :: fields := t.text.splitOn "." | none
  let width ← fields.getLast?
  let fmt ← PackedLayout.parse? width true
  let src := fields.dropLast.foldl (fun e f => Expr.field e {t with text := f}) (.name {t with text := root})
  return ⟨src,{t with text := width},fmt,order⟩

def PackedLayout.access? : Expr → Option PackedLayout
  | .field _ tag => parse? tag.text
  | e => (orderedField? e).map (·.layout)

end Vive.Surface.Frame
