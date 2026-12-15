-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result
import Vive.Core.ByteLiterals.Hex

namespace Vive.Core.ByteLiterals

@[inline] def binary (token : String) := token.front == 'b' && token.get ⟨1⟩ == '"'

@[inline] def quoted (token : String) := token.front == '"' || binary token

/-- Each of the short escapes supplies a single byte. -/
def shortEscape : Char → Option UInt8
  | '"' => some 34 | '\\' => some 92
  | 'n' => some 10 | 'r' => some 13 | 't' => some 9 | '0' => some 0
  | _ => none

@[inline] def pushScalar (emit : α → UInt8 → α) (acc : α) (c : Char) : α :=
  if c.val ≤ 127 then emit acc c.val.toUInt8 else wide
where
  @[specialize] wide := inline List.foldl emit acc (inline String.utf8EncodeChar c)

/-- A prefix above U+10FFFF cannot become a valid scalar. Keep one
    out-of-range value and still read through the closing brace. -/
def unicode (token : String) (start : String.Pos) :
    Result (Char × {stop : String.Pos // start.byteIdx < stop.byteIdx}) :=
  if token.get start == '{' then
    if token.get (token.next start) == '}' then throw "expected a hex digit in Unicode escape"
    else digits (token.next start) (token.lt_next start) 0
  else throw "expected { after \\u"
where
  digits (i : String.Pos) (advanced : start.byteIdx < i.byteIdx) (value : Nat) :
      Result (Char × {stop : String.Pos // start.byteIdx < stop.byteIdx}) :=
    if h : token.atEnd i then throw "unterminated Unicode escape" else
    let c := token.get' i h
    let next := token.next' i h
    have moved : start.byteIdx < next.byteIdx := Nat.lt_trans advanced (token.lt_next i)
    if c == '}' then
      if value.isValidChar then pure (Char.ofNat value,⟨next,moved⟩)
      else throw "invalid Unicode scalar"
    else
      match hex c with
      | none => throw "expected a hex digit or } in Unicode escape"
      | some d => digits next moved (min (value * 16 + d) 0x110000)
  termination_by token.utf8ByteSize - i.byteIdx
  decreasing_by
    exact Nat.sub_lt_sub_left (by simpa [String.atEnd] using h) (token.lt_next i)

/-- Text emits UTF-8. A b-prefixed literal can supply arbitrary octets.
    Neither form adds a terminator. -/
@[inline] def fold (token : String) (emit : α → UInt8 → α) (init : α) : Result α :=
  if token.front == '"' then read false ⟨1⟩ init
  else if binary token then read true ⟨2⟩ init
  else throw "expected a text or byte literal"
where
  @[specialize] read (octets : Bool) (pos : String.Pos) (acc : α) : Result α :=
    if h : token.atEnd pos then throw "unterminated byte literal" else
    let c := token.get' pos h
    let next := token.next' pos h
    if c == '"' then
      if token.atEnd next then pure acc else throw "unexpected text after byte literal"
    else if c == '\\' then
      if slash : token.atEnd next then throw "unterminated byte literal" else
      let escape := token.get' next slash
      let after := token.next' next slash
      if escape == 'x' then
        if !octets then throw "use b\"...\" for a \\x byte escape" else
        if h₁ : token.atEnd after then throw "unknown byte escape '\\x'" else
        let low := token.next' after h₁
        if h₂ : token.atEnd low then throw "unknown byte escape '\\x'" else
        match hex (token.get' after h₁), hex (token.get' low h₂) with
        | some hi, some lo => read octets (token.next' low h₂) (emit acc (16 * hi + lo).toUInt8)
        | _, _ => throw "expected two hex digits after \\x"
      else if escape == 'u' then
        if octets then throw "use \"...\" for a \\u Unicode escape" else
        match unicode token after with
        | .error msg => throw msg
        | .ok (scalar,stop) => read octets stop.val (pushScalar emit acc scalar)
      else
        match shortEscape escape with
        | some b => read octets after (emit acc b)
        | none => throw s!"unknown byte escape '\\{escape}'"
    else if c == '\n' then throw "line break in quoted literal"
    else read octets next (pushScalar emit acc c)
  termination_by token.utf8ByteSize - pos.byteIdx
  decreasing_by
    all_goals
      have live : pos.byteIdx < token.utf8ByteSize := by simpa [String.atEnd] using h
      apply Nat.sub_lt_sub_left live
      try apply Nat.lt_trans _ stop.property
      simp +zetaDelta only [String.next'_eq]
      repeat first | exact token.lt_next _ | apply Nat.lt_trans _ (token.lt_next _)

/-- Count decoded octets, starting at the preceding row's endpoint if supplied. -/
def measure (token : String) (base := 0) : Result Nat := fold token (fun n _ => n+1) base

def decode (token : String) : Result (Array UInt8) := fold token Array.push #[]

@[inline] def packed (token : String) :=
  token.front == 'b' && token.get ⟨1⟩ == 'e' && token.get ⟨2⟩ == '"'

/-- Decode the octets of one big-endian table entry. -/
@[inline] def decodePacked (token : String) : Result (Array UInt8) :=
  if packed token then fold.read token Array.push true ⟨3⟩ #[]
  else .error s!"expected a word literal, got '{token}'"

end Vive.Core.ByteLiterals
