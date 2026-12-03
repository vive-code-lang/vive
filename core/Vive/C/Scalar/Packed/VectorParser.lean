-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Packed.VectorTerms

/-! Read the Clang branch of a helper from its complete definition.
    Type widths and lengths, memcpy operands, shuffle indices and
    conversion widths participate in the check. -/
namespace Vive.C.Scalar.Packed.Vector
open Core.IR (LaneWidth)

private def typedef (name : String) (n : Nat) (text : String) : Option Nat := do
  let [.name "typedef",.name unsigned,.name id,.name "__attribute__",.symbol "(",.symbol "(",
       .name "ext_vector_type",.symbol "(",.number count,.symbol ")",.symbol ")",.symbol ")",.symbol ";"] ←
    Lexer.tokenize text | none
  let t ← CType.parse? unsigned
  guard (!t.signed && id == name && count == n)
  return t.bits

private def optional (name : String) (n : Nat) (lines : List String) : Option Nat × List String :=
  match lines with
  | [] => (none,[])
  | line :: rest => match typedef name n line with
    | none => (none,lines)
    | some k => (some k,rest)

private def captures : List String → Sources × List String
  | "L x; __builtin_memcpy(&x, &a, sizeof a);" :: "L y; __builtin_memcpy(&y, &b, sizeof b);" :: rest => (.both,rest)
  | "L x; __builtin_memcpy(&x, &a, sizeof a);" :: rest => (.left,rest)
  | rest => (.raw,rest)

private def indices : Tokens → Option (List Nat)
  | [.number i,.symbol ")",.symbol ";"] => some [i]
  | .number i :: .symbol "," :: rest => (indices rest).map (i :: ·)
  | _ => none

/-- For the sole cast of a scalar constant to L, retain its element
    conversion. The consumer broadcasts the resulting scalar. -/
private def broadcast (w : LaneWidth) : Tokens → Tokens
  | .symbol "(" :: .name "L" :: .symbol ")" :: .name name :: rest =>
    if name == s!"UINT{w.bits}_MAX" then
      .symbol "(" :: .name s!"uint{w.bits}_t" :: .symbol ")" :: .name name :: broadcast w rest
    else .symbol "(" :: .name "L" :: .symbol ")" :: .name name :: broadcast w rest
  | t :: rest => t :: broadcast w rest
  | [] => []

private def element (w : LaneWidth) : Tokens → Option Operation
  | .name "__builtin_shufflevector" :: .symbol "(" :: .name "x" :: .symbol "," :: rest =>
    match rest with
    | .name "y" :: .symbol "," :: order => (indices order).map (.shuffle true)
    | .symbol "(" :: .name "L" :: .symbol ")" :: .number 0 :: .symbol "," :: order => (indices order).map (.shuffle false)
    | _ => none
  | ts => (operand (broadcast w ts)).map .element

private def result (w : LaneWidth) : Option Nat → Option Nat → List String → Option Operation
  | some bits,none,["return __builtin_reduce_add(__builtin_convertvector(x, W));","}"] => some (.sum bits)
  | some bits,some total,
      ["return __builtin_reduce_add(__builtin_convertvector(__builtin_convertvector(x, W) * __builtin_convertvector(y, W), S));","}"] =>
    some (.dot bits total)
  | none,none,[line,"uint64_t r; __builtin_memcpy(&r, &z, sizeof r); return r;","}"] => do
    let .name "L" :: .name "z" :: .symbol "=" :: ts ← Lexer.tokenize line | none
    element w ts
  | _,_,_ => none

def read (name : String) (w : LaneWidth) (text : String) : Option Code := do
  let head :: rest ← lines true name text | none
  guard (typedef "L" (size w) head = some w.bits)
  let (width,rest) := optional "W" (size w) rest
  let (total,rest) := optional "S" (size w) rest
  let (s,rest) := captures rest
  return ⟨s,← result w width total rest⟩

end Vive.C.Scalar.Packed.Vector
