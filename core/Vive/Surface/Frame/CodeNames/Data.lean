-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns.Cells

/-! Literal payloads and offset tables shared by framed emission and
    the independent source reader. -/
namespace Vive.Surface.Frame

def packedWords (values : Array Nat) (width := 8) : String := Id.run do
  let mut out := "\""
  for n in values do
    for i in [:width] do
      out := out ++ "\\x" ++ (n >>> (8*i)).toUInt8.toBitVec.toHex
  return out.push '"'

private def bytePool (rows : Array Source.Line) (cell : Source.Line → Except String String) :
    Except String BytePool := do
  let mut hex := ""
  let mut offsets := #[0]
  for i in [1:rows.size] do
    let bytes ← cell rows[i]!
    hex := hex ++ bytes
    offsets := offsets.push (hex.utf8ByteSize / 2)
  let stop := offsets.back!
  let layout : Core.ByteLayout :=
    if stop < 2^8 then .u8 else if stop < 2^16 then .u16le else if stop < 2^32 then .u32le else .u64le
  return ⟨rows.size-1,layout,packedWords offsets layout.bytes,CodeColumns.byteToken hex⟩

/-- The first row is the schema. Source and archived rows supply the same hex
    bytes for a literal read and for the shared runtime pool. -/
private def byteColumn (attrs : CodeGroup.Attributes) (col : CodeColumns.Column) (j : Nat) : ByteColumn :=
  let rows := attrs.declaration.body
  let cell := CodeColumns.byteValue attrs col j
  let literal? (index : String) := do
    let i ← index.toNat?
    let row ← rows[i+1]?
    let hex ← (cell row).toOption
    return (CodeColumns.byteToken hex, hex.utf8ByteSize / 2)
  ⟨literal?, Thunk.mk fun _ => bytePool rows cell⟩

/-- Resolve a column through the same imports as its vocabulary. A numeric
    table takes precedence over byte columns at any split of the name. -/
def Codes.column? (codes : Codes) (name : String) : Except String (Option TableKind) := do
  let mut family := ""
  let mut byteColumns := []
  for c in name.toList do
    if c == '_' then
      if let some attrs := (codes.group? family).bind (·.attributes) then
        let .ok fields := CodeColumns.columns attrs.declaration id
          | throw s!"invalid columns in '{family}'"
        for (col,j) in fields.zipIdx do
          if col.name == name then
            if let some (_,kind) := col.numericTable? then return some kind
            byteColumns := byteColumn attrs col j :: byteColumns
    family := family.push c
  match byteColumns with
  | [] => return none
  | [col] => return some (.bytes col)
  | _ => throw s!"ambiguous byte column '{name}'"

def CodeGroup.spellings (g : CodeGroup) : Array Nat × BytePool := Id.run do
  let sorted := g.members.qsort (·.2 < ·.2)
  let mut labels := ""
  let mut offsets := #[0]
  for (name,_) in sorted do
    labels := labels ++ name
    offsets := offsets.push labels.utf8ByteSize
  let table := packedWords offsets
  return (sorted.map Prod.snd,⟨sorted.size,.u64le,table,"\"" ++ labels ++ "\""⟩)

end Vive.Surface.Frame
