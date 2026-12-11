-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.CSignatures
import Vive.Core.Native.Operands

/-! Emit literal storage shared by checked instructions, loops and linked workers. -/
namespace Vive.Core.Native

/-- A C string has static storage duration. Three octal digits per byte
    keep arbitrary data independent of source encoding and adjacent digits. -/
private def byteString (data : Array UInt8) : String :=
  "\"" ++ String.mk (data.toList.flatMap fun b =>
    let n := b.toNat
    ['\\', (n / 64).digitChar, (n / 8 % 8).digitChar, (n % 8).digitChar]) ++ "\""

def Emitter.byteLiteralDecl (e : Emitter) (i : Nat) (literal : ByteLiteral) : String :=
  match literal.linked with
  | some (symbol,extent) =>
    s!"  extern const uint8_t {symbol}[{extent}];\n" ++
      "  vv_bytes " ++ e.place i ++ " = { " ++ symbol ++ ", sizeof " ++ symbol ++ " };"
  | none =>
    "  vv_bytes " ++ e.place i ++ " = { (const uint8_t *)" ++ byteString literal.data ++
      ", " ++ toString literal.data.size ++ " };"

/-- Group literals into lines. Only 64-bit entries need an unsigned suffix. -/
def tableDeclaration (words : Array UInt64) (width : WordWidth) (name : Option String := none) : String := Id.run do
  let mut rows := #[]
  let mut row := #[]
  let suffix := if width == .u64 then "ULL" else ""
  for w in words do
    row := row.push (toString w ++ suffix)
    if row.size == 24 then
      rows := rows.push ("    " ++ String.intercalate "," row.toList)
      row := #[]
  unless row.isEmpty do rows := rows.push ("    " ++ String.intercalate "," row.toList)
  let spec := "const uint" ++ toString width.bits ++ "_t "
  let header := name.elim ("static " ++ spec ++ "table") (spec ++ ·)
  return header ++ "[] = {\n" ++
    String.intercalate ",\n" rows.toList ++ "\n  };"

/-- A reader can survive edits to the entries. Its bounds check and address
    calculation depend on the shape, which is part of the link name. -/
structure TableShape where
  width : WordWidth
  count : Nat

def TableShape.ofTable (t : WordTable) : TableShape := ⟨t.width, t.words.size⟩

/-- Substitutions selected by the linker for this translation unit. -/
structure TableReads where
  literal? : String → Option TableShape := fun _ => none
  image? : String → Option RowImage := fun _ => none

def TableShape.symbol (t : TableShape) (name : String) :=
  s!"vv_data_{t.width.bits}_{t.count}_{name}"

def TableShape.declaration (t : TableShape) (name : String) :=
  HostABI.hidden s!"extern const uint{t.width.bits}_t {t.symbol name}[];"

def tableDefinition (name : String) (t : WordTable) :=
  let shape := TableShape.ofTable t
  shape.declaration name ++ "\n" ++ tableDeclaration t.words t.width (some (shape.symbol name))

def TableShape.getter (t : TableShape) (e : Emitter) (name prototype : String) : String :=
  let index := e.place 0
  C.function prototype [
    .text s!"  if ({index} >= UINT64_C({t.count})) return false;",
    .text s!"  {index} = {t.symbol name}[{index}];",
    .text "  return true;"]

end Vive.Core.Native
