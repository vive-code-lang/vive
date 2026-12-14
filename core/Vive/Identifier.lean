-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet
import Vive.Text.Escape

/-- Find a repeated name. Compare short lists directly. Larger scopes
    need only one hash-table operation per name. -/
@[specialize] def Vive.duplicate? [BEq α] [Hashable α] (xs : List α) : Option α :=
  let n := xs.length
  if n ≤ 16 then direct xs else scan (.emptyWithCapacity n) xs
where
  @[specialize] direct : List α → Option α
    | [] => none
    | x :: xs => if xs.contains x then some x else direct xs
  @[specialize] scan (seen : Std.HashSet α) : List α → Option α
    | [] => none
    | x :: xs =>
      let next := seen.containsThenInsert x
      if next.1 then some x else scan next.2 xs

@[inline] def Vive.allDistinct [BEq α] [Hashable α] (xs : List α) : Bool :=
  (duplicate? xs).isNone

namespace Vive.Identifier

/-- Resolve a slot index to its source name only when reporting a duplicate. -/
@[inline] def distinct [BEq α] [Hashable α] [ToString α] (kind : String) (xs : List α)
    (name : α → String := toString) : Except String Unit :=
  match duplicate? xs with
  | none => .ok ()
  | some x => .error s!"duplicate {kind} '{name x}'"

/-- A fragment's marked local names cannot be written as lexical tokens. -/
def privatePrefix := "#`local_"

def privateName (text : String) :=
  text.front == privatePrefix.front && text.extract 0 privatePrefix.endPos == privatePrefix

/-- Byte offset after the identifier starting at a UTF-8 boundary.
    File-qualified identities start after their private marker. -/
@[inline] def prefixEnd? (name : String) (allowHyphen := false) (start := 0) : Option Nat :=
  if start < name.utf8ByteSize then
    let first := Text.scalarAt name start
    let rest := fun c : Char => c.isAlphanum || c == '_' || (allowHyphen && c == '-')
    if first.isAlpha || first == '_' then
      some (Text.scan name rest (start + inline first.utf8Size))
    else none
  else none

@[inline] def valid (name : String) (allowHyphen := false) : Bool :=
  (prefixEnd? name allowHyphen).any (· == name.utf8ByteSize)

private def escape (c : Char) (_ : ¬c.isAlphanum) :=
  "_" ++ String.mk (Nat.toDigits 16 c.toNat) ++ "_"

/-- Share the spellings of punctuation in paths, types and generated names. -/
private def asciiEscapes := Array.ofFn fun n : Fin 128 =>
  let c := Char.ofNat n.val
  if h : c.isAlphanum then "" else escape c h

@[inline] private def cachedEscape (c : Char) (h : ¬c.isAlphanum) :=
  (asciiEscapes[c.toNat]?).getD (escape c h)

@[csimp] private theorem escape_eq : escape = cachedEscape := by
  funext c h
  simp only [cachedEscape, asciiEscapes, Array.getElem?_ofFn]
  split <;> simp [h]

/-- Append a length-delimited native name without building a separate component. -/
def appendComponent (out s : String) : String :=
  let raw := Text.appendEscaped Char.isAlphanum append "" s
  ((Text.appendPlain out (toString raw.length)).push '_') ++ raw
where
  @[inline] append (out : String) (c : Char) :=
    if h : c.isAlphanum then out.push c else out ++ escape c h

def component (s : String) : String := appendComponent "" s

/-- Length-delimited C components in their native order. -/
def sequence (xs : List String) := xs.foldl appendComponent ""

end Vive.Identifier
