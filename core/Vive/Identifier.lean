import Std.Data.HashSet

/-- Check declaration names and slot indices once each, in source order. -/
@[specialize] def Vive.allDistinct [BEq α] [Hashable α] : List α → Bool
  | [] | [_] => true
  | xs => Id.run do
    let mut seen : Std.HashSet α := {}
    for x in xs do
      if seen.contains x then return false
      seen := seen.insert x
    return true

namespace Vive.Identifier

/-- A fragment's marked local names cannot be written as lexical tokens. -/
def privatePrefix := "#`local_"

def privateName (text : String) :=
  text.front == privatePrefix.front && text.startsWith privatePrefix

/-- ASCII identifier spelling. Vive source also permits hyphens after the first character. -/
@[inline] def valid (name : String) (allowHyphen : Bool := false) : Bool :=
  let first := name.front
  !name.isEmpty && (first.isAlpha || first == '_') && (name.toSubstring.drop 1).all (fun c =>
    c.isAlphanum || c == '_' || (allowHyphen && c == '-'))

private def escape (n : Nat) := "_" ++ String.mk (Nat.toDigits 16 n) ++ "_"

/-- Share the spellings of punctuation in paths, types and generated names. -/
private def asciiEscapes := Array.ofFn fun n : Fin 128 => escape n

private def cachedEscape (n : Nat) := (asciiEscapes[n]?).getD (escape n)

@[csimp] private theorem escape_eq : escape = cachedEscape := by
  funext n
  simp only [cachedEscape, asciiEscapes, Array.getElem?_ofFn]
  split <;> rfl

/-- Injective C identifier component for package, type and instance names. -/
def component (s : String) : String :=
  let out := s.foldl (fun out c =>
    if c.isAlphanum && c.toNat < 128 then out.push c else out ++ escape c.toNat) ""
  s!"{out.length}_{out}"

/-- Length-delimited C components in their native order. -/
abbrev sequence (xs : List String) := String.join (xs.map component)

end Vive.Identifier
