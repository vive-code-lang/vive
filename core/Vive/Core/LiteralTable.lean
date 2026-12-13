-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.WordLiteral
import Vive.Source.Word

/-! A dense literal table is a checked in-place word procedure. The immutable
    data belongs to its lookup instruction, rather than to runtime storage. -/
namespace Vive.Core

def tableWidth (s : String) : Result WordWidth :=
  match IR.WordWidth.ofName? (IR.WordWidth.storageName s) with
  | some w => .ok w
  | none => .error s!"unsupported table width '{s}'; expected u8, u16, u32, u64 or word"

namespace WordTable

def maxWord (width : WordWidth) := ((2 ^ width.bits : Nat) - 1).toUInt64

def byteEntry (width : WordWidth) (token : String) : Result UInt64 := do
  unless token.startsWith "be\"" do throw s!"expected a word literal, got '{token}'"
  let bytes ← ByteLiterals.decode ("b" ++ token.drop 2)
  let count := width.bits / 8
  unless bytes.size == count do
    throw s!"big-endian entry has {bytes.size} bytes, expected {count} for u{width.bits}"
  return bytes.foldl (fun word byte => (word <<< 8) ||| byte.toUInt64) 0

def scalar (width : WordWidth) (token : String) : Result UInt64 := do
  match ← wordLiteral? token with
  | some n => pure n
  | none => byteEntry width token

def check (t : WordTable) : Result Unit := do
  TableSpec.checkCount t.words.size
  let max := maxWord t.width
  for i in [:t.words.size] do
    if t.words[i]! > max then throw s!"table entry {i} does not fit in u{t.width.bits}"

def appendEntry (name location : String) (width : WordWidth) (max : UInt64) (data : Array UInt64)
    (token : String) : Result (Array UInt64) := do
  let i := data.size
  let atRow := fun msg => s!"{location}: table '{name}'[{i}]: {msg}"
  if ByteLiterals.quoted token then
    unless width == .u8 do throw <| atRow "a quoted byte sequence requires a u8 table"
    let bytes ← (ByteLiterals.decode token).mapError atRow
    if i + bytes.size > TableSpec.maxCount then throw <| atRow s!"more than {TableSpec.maxCount} entries"
    return bytes.foldl (fun words byte => words.push byte.toUInt64) data
  if i == TableSpec.maxCount then throw <| atRow s!"more than {TableSpec.maxCount} entries"
  let n ← (scalar width token).mapError atRow
  if n > max then throw <| atRow s!"'{token}' does not fit in u{width.bits}"
  return data.push n

def appendRow (name : String) (width : WordWidth) (max : UInt64) (initial : Array UInt64)
    (row : Line) : Result (Array UInt64) :=
  row.words.foldlM (appendEntry name row.location width max) initial

/-- Decode a single lexical row. A quoted empty string contributes zero elements. -/
def decodeRow (name : String) (width : WordWidth) (row : Line) : Result (Array UInt64) :=
  appendRow name width (maxWord width) #[] row

def worker (name file loc : String) (isPrivate : Bool) (table : WordTable) (sourceName := name) : Proc :=
  let reg := { name := "index", ty := .word, live := true, location := some loc : Slot }
  {
    name, sourceName, origin := file, location := loc, isPrivate, params := [], args := [reg],
    locals := [], yes := [reg.name], no := [reg.name], labels := [("outside", 2)], body := #[
      { location := loc, content := ["table.lookup", reg.name, "else", "outside"], literalTable := some table },
      { location := loc, content := ["return", "ok"] }, { location := loc, content := ["return", "err"] }] }

def procedure (name file loc : String) (isPrivate : Bool) (width : WordWidth)
    (rows : Array Line) (sourceName := name) : Result Proc := do
  let data ← rows.foldlM (appendRow sourceName width (maxWord width)) #[]
  if data.isEmpty then throw s!"{loc}: table '{sourceName}' must have at least one entry"
  return worker name file loc isPrivate ⟨width, data⟩ sourceName

end WordTable
end Vive.Core
