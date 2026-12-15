-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet
import Vive.Text.Escape

/-- Compare short lists directly and index larger scopes by name. -/
@[specialize] def Vive.duplicate? [BEq α] [Hashable α] (xs : List α) : Option α :=
  let n := xs.length
  if n ≤ 16 then direct xs else scan (.emptyWithCapacity n) xs
where
  @[specialize] direct : List α → Option α
    | [] => none
    | x :: xs => if xs.contains x then some x else direct xs
  @[specialize] scan (seen : Std.HashSet α) : List α → Option α
    | [] => none
    | x :: xs => if seen.contains x then some x else scan (seen.insert x) xs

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
    The initial ASCII letter or underscore occupies one byte. -/
@[inline] def prefixEnd? (name : String) (allowHyphen := false) (start := 0) : Option Nat :=
  if h : name.atEnd ⟨start⟩ then none else
    let first := name.get' ⟨start⟩ h
    if first.isAlpha || first == '_' then some (rest (start + 1)) else none
where
  @[noinline, simp] rest (i : Nat) :=
    Text.scan name (fun c => c.isAlphanum || c == '_' || (allowHyphen && c == '-')) i

@[inline] def valid (name : String) (allowHyphen := false) (start := 0) : Bool :=
  (prefixEnd? name allowHyphen start).any (· == name.utf8ByteSize)

/-- A qualified name contains one or more identifiers separated by dots. -/
def validPath (name : String) (hyphen := false) := go 0
where
  go (start : Nat) : Bool :=
    match h : prefixEnd? name hyphen start with
    | none => false
    | some stop => stop == name.utf8ByteSize || (name.get ⟨stop⟩ == '.' && go (stop+1))
  termination_by name.utf8ByteSize - start
  decreasing_by
    unfold prefixEnd? at h
    split at h <;> try contradiction
    rename_i live
    dsimp only at h
    split at h <;> try contradiction
    have moved : start < stop := by
      rw [←Option.some.inj h]
      exact Text.skip_ge name name.endPos _ ⟨start+1⟩
    exact Nat.sub_lt_sub_left (by simpa [String.atEnd] using live) (by omega)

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

/-- Re-escaping a worker's underscores doubles them at each nesting
    level. A distinct tag keeps verbatim names apart from escaped ones. -/
def workerComponent (name : String) :=
  if name.front == '_' && valid name then "w" ++ toString name.length ++ "_" ++ name
  else component name

/-- Length-delimited C components in their native order. -/
def sequence (xs : List String) := xs.foldl appendComponent ""

end Vive.Identifier
