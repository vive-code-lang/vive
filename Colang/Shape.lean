import Std

namespace Colang.Shape

/-- Distinct nominal records with inline byte-array payloads (alignment one). -/
structure RecordType where
  name : Nat
  width : Nat

structure Row (t : RecordType) where
  payload : Vector UInt8 t.width

inductive Query where
  | length
  | bytes

private def byteCount : List (Row t) → Nat
  | [] => 0
  | x :: tail => x.payload.toArray.size + byteCount tail

def Query.eval (q : Query) (slice : List (Row t)) : Nat :=
  match q with
  | .length => slice.length
  | .bytes => byteCount slice

/-- Native body: multiply the element count by this factor. Its machine
    arguments contain neither the nominal type nor a type dictionary. -/
def Query.lower (q : Query) (t : RecordType) : Nat :=
  match q with
  | .length => 1
  | .bytes => t.width

/-- The factor computes the source query for every typed slice. On the native
    size_t ABI this holds for representable sizes of actual backed slices. -/
theorem lower_correct (q : Query) (slice : List (Row t)) :
    slice.length * q.lower t = q.eval slice := by
  cases q with
  | length => simp [Query.lower, Query.eval]
  | bytes =>
    change slice.length * t.width = byteCount slice
    induction slice with
    | nil => simp [byteCount]
    | cons x xs ih =>
      simp [byteCount, Nat.add_mul, ih, x.payload.size_toArray, Nat.add_comm]

/-- Code sharing by factor is exact for these two queries. -/
theorem same_behavior_iff (a b : Nat) : (∀ n : Nat, n * a = n * b) ↔ a = b :=
  ⟨fun h => by simpa using h 1, fun h _ => by rw [h]⟩

private def symbol (factor : Nat) : String := s!"colang_q{factor}"

private def function (factor : Nat) : String :=
  let expr := if factor = 1 then "n" else s!"n * (size_t){factor}"
  "static size_t " ++ symbol factor ++ "(const void *p, size_t n) {\n" ++
  "  (void)p;\n  return " ++ expr ++ ";\n}\n"

/-- Export the entire instantiation table so an external caller can reach each
    entry. Bodies with the same erased operation share one implementation. -/
def translationUnit (q : Query) (lastIndex : Nat) : String :=
  let keys := (List.range (lastIndex + 1)).map fun i => q.lower ⟨i, i + 1⟩
  let functions := String.intercalate "\n" (keys.eraseDups.map function)
  "#include <stddef.h>\n\ntypedef size_t (*colang_size_query)(const void *, size_t);\n\n" ++
  functions ++ "\ncolang_size_query const colang_table[] = {\n  " ++
  String.intercalate ", " (keys.map symbol) ++ "\n};\n"

end Colang.Shape
