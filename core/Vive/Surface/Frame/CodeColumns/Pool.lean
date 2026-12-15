-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Source

namespace Vive.Surface.Frame

namespace CodeColumns
open Source (Line)

/-- Header byte columns contain two hex digits per byte. Reconstruct one
    literal token so zero, quotes and arbitrary bytes survive substitution. -/
def byteToken (hex : String) : String :=
  let (s,_) := hex.foldl (fun (s,first) c =>
    ((if first then s ++ "\\x" else s).push c,!first)) ("b\"",true)
  s.push '"'

/-- Read the same hex bytes from the checked source cell and the archived header. -/
def byteValue (attrs : CodeGroup.Attributes) (col : Column) (j : Nat) (row : Line) :
    Except String String := do
  let some raw := row.words[j+1]? | invalidCodeRow row s!"missing column '{col.name}'"
  match attrs with
  | .compiled _ => pure raw
  | .source .. =>
    (foldBytes raw Core.ByteLiterals.appendHexByte "").tryCatch fun msg => invalidCodeRow row s!"column '{col.field}': {msg}"

end CodeColumns

/-- A column skips its schema. A header stores two digits per byte. -/
def BytePool.column (rows : Array Source.Line) (cell : Source.Line → Except String String) :
    Except String BytePool := do
  let (hex,offsets) ← rows.foldlM (fun buf row => do
    return BytePool.append (fun s => s.utf8ByteSize / 2) buf (← cell row)) ("",#[0]) (start := 1)
  let layout := BytePool.layoutFor offsets.back!
  return ⟨rows.size-1,layout,BytePool.words offsets layout.bytes,CodeColumns.byteToken hex⟩

/-- The first row is the schema. Source and archived rows supply the same hex
    bytes for a literal read and for the shared runtime pool. -/
def ByteColumn.read (attrs : CodeGroup.Attributes) (col : CodeColumns.Column) (j : Nat) : ByteColumn :=
  let rows := attrs.declaration.body
  let cell := CodeColumns.byteValue attrs col j
  let literal? (index : String) := do
    let i ← index.toNat?
    let row ← rows[i+1]?
    let hex ← (cell row).toOption
    return (CodeColumns.byteToken hex, hex.utf8ByteSize / 2)
  ⟨literal?, Thunk.mk fun _ => BytePool.column rows cell⟩

end Vive.Surface.Frame
