import Vive.Core.IR.Program

namespace Vive.Core.ByteLiterals

def hex (c : Char) : Option Nat := do
  if '0' ≤ c && c ≤ '9' then return c.toNat - '0'.toNat
  let c := c.toLower
  if 'a' ≤ c && c ≤ 'f' then return 10 + c.toNat - 'a'.toNat
  none

/-- Each of the short escapes supplies a single byte. -/
def shortEscape : Char → Option UInt8
  | '"' => some 34 | '\\' => some 92
  | 'n' => some 10 | 'r' => some 13 | 't' => some 9 | '0' => some 0
  | _ => none

/-- Quoted text is UTF-8. A hex escape denotes one byte, including values
    that do not encode text. No terminator is included in the view. -/
def decode (token : String) : Result (Array UInt8) :=
  match token.toList with
  | '"' :: rest => read rest #[]
  | _ => throw "expected a quoted byte literal"
where
  read : List Char → Array UInt8 → Result (Array UInt8)
    | ['"'], bytes => pure bytes
    | '"' :: _, _ => throw "unexpected text after byte literal"
    | '\\' :: 'x' :: a :: b :: rest, bytes => do
      let some hi := hex a | throw "expected two hex digits after \\x"
      let some lo := hex b | throw "expected two hex digits after \\x"
      read rest (bytes.push (16 * hi + lo).toUInt8)
    | '\\' :: c :: rest, bytes => do
      let some b := shortEscape c | throw s!"unknown byte escape '\\{c}'"
      read rest (bytes.push b)
    | c :: rest, bytes =>
      let bytes := if c.toNat < 128 then bytes.push c.toNat.toUInt8
        else (String.singleton c).toUTF8.data.foldl Array.push bytes
      read rest bytes
    | [], _ => throw "unterminated byte literal"

/-- Each procedure shares a single local descriptor for identical bytes. -/
def bind (slots : Array Slot) (data : Array UInt8) (location : String) : String × Array Slot :=
  match slots.find? (fun s => s.byteLiteral.any (fun b => b.linked.isNone && b.data == data)) with
  | some slot => (slot.name, slots)
  | none =>
    let name := s!"(byte literal {slots.size})"
    (name, slots.push { name, ty := .bytes, live := true, location := some location,
                        byteSource := some (.literal { data }) })

/-- Reassign region indices after specialization as well as on the first check.
    Only the reference host needs the pool. Native workers embed the same data. -/
def intern (p : Checked) : Checked := Id.run do
  unless p.procs.any (fun proc => proc.decl.locals.any (·.byteLiteral.isSome)) do return p
  let mut data : Array (Array UInt8) := #[]
  let mut procs := #[]
  for proc in p.procs do
    if !proc.decl.locals.any (·.byteLiteral.isSome) then
      procs := procs.push proc
      continue
    let mut locals := #[]
    for slot in proc.decl.locals do
      if let some literal := slot.byteLiteral then
        let region := (data.findIdx? (· == literal.data)).getD data.size
        if region == data.size then data := data.push literal.data
        locals := locals.push { slot with byteSource := some (.literal { literal with region }) }
      else locals := locals.push slot
    procs := procs.push { proc with decl := { proc.decl with locals := locals.toList } }
  return { p with procs := procs.toList, byteData := data }

end Vive.Core.ByteLiterals
