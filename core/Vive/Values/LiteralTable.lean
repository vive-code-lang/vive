import Vive.Values.ByteLiterals

/-! A dense literal table is a checked in-place word procedure. The immutable
    data belongs to its lookup instruction, rather than to runtime storage. -/
namespace Vive.Values

def WordWidth.parse : String → Result WordWidth
  | "u8" => pure .u8 | "u16" => pure .u16 | "u32" => pure .u32 | "u64" => pure .u64
  | s => throw s!"unsupported table width '{s}'; expected u8, u16, u32 or u64"

/-- A nonliteral may name a word register in an instruction. Hexadecimal
    spellings, including malformed ones, never name a register. -/
def wordLiteral? (token : String) : Result (Option UInt64) := do
  unless token.front.isDigit do return none
  let n ← if token.startsWith "0x" || token.startsWith "0X" then do
    let decoded := if token.length > 2 && !token.contains '_' then Lean.Syntax.decodeNatLitVal? token else none
    let some n := decoded | throw s!"malformed hexadecimal word literal '{token}'"
    pure (some n)
  else pure token.toNat?
  let some n := n | return none
  unless n < 2^64 do throw s!"word literal '{token}' is out of range"
  return some n.toUInt64

private def WordWidth.maxWord (width : WordWidth) := ((2 ^ width.bits : Nat) - 1).toUInt64

private def WordWidth.byteEntry (width : WordWidth) (token : String) : Result UInt64 := do
  unless token.startsWith "be\"" do throw s!"expected a word literal, got '{token}'"
  let bytes ← ByteLiterals.decode (token.drop 2)
  let count := width.bits / 8
  unless bytes.size == count do
    throw s!"big-endian entry has {bytes.size} bytes, expected {count} for u{width.bits}"
  return bytes.foldl (fun word byte => (word <<< 8) ||| byte.toUInt64) 0

def WordTable.check (t : WordTable) : Result Unit := do
  TableSpec.checkCount t.words.size
  let max := t.width.maxWord
  for i in [:t.words.size] do
    if t.words[i]! > max then throw s!"table entry {i} does not fit in u{t.width.bits}"

def WordTable.procedure (name file loc : String) (isPrivate : Bool) (width : WordWidth)
    (rows : Array Line) : Result Proc := do
  let mut data := #[]
  let max := width.maxWord
  for row in rows do
    for token in row.words do
      let i := data.size
      let atRow := fun msg => s!"{row.location}: table '{name}'[{i}]: {msg}"
      if token.startsWith "\"" then
        unless width == .u8 do throw <| atRow "a quoted byte sequence requires a u8 table"
        let bytes ← (ByteLiterals.decode token).mapError atRow
        if i + bytes.size > TableSpec.maxCount then throw <| atRow s!"more than {TableSpec.maxCount} entries"
        data := bytes.foldl (fun words byte => words.push byte.toUInt64) data
        continue
      if i == TableSpec.maxCount then throw <| atRow s!"more than {TableSpec.maxCount} entries"
      let n ← match ← (wordLiteral? token).mapError atRow with
        | some n => pure n
        | none => (width.byteEntry token).mapError atRow
      if n > max then throw <| atRow s!"'{token}' does not fit in u{width.bits}"
      data := data.push n
  if data.isEmpty then throw s!"{loc}: table '{name}' must have at least one entry"
  let reg := { name := "index", ty := .word, live := true, location := some loc : Slot }
  return {
    name, origin := file, location := loc, isPrivate, params := [], args := [reg],
    locals := [], yes := [reg.name], no := [reg.name], labels := [("outside", 2)], body := #[
      { location := loc, words := ["table.lookup", reg.name, "else", "outside"], literalTable := some ⟨width, data⟩ },
      { location := loc, words := ["return", "ok"] }, { location := loc, words := ["return", "err"] }] }

end Vive.Values
