-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.TokenReader
import Vive.C.Storage.Layout
import Vive.C.MemberParser

/-! Read the typedef prefix of a group of C declarations. A worker's
generated nominal names resolve only through the declarations in its
own translation unit. Type aliases are processed in source order. -/
namespace Vive.C.Storage.Parser
open Scalar (Tokens)

abbrev Read := Scalar.TokenReader

def ctype : Read Ty := fun ts => do
  let (ro,ts) := match ts with | .name "const" :: rest => (true,rest) | _ => (false,ts)
  let (t,ts) ← match ts with
    | .name "unsigned" :: .name "char" :: rest => some (Ty.u8,rest)
    | .name name :: rest => do
      guard (name.startsWith "type_" || name.startsWith "ref_" || name.startsWith "vv_" || name == "void" || (integer? name).isSome)
      some (Ty.named name,rest)
    | _ => none
  if let .symbol "*" :: rest := ts then return (.ptr t ro,rest)
  return (t,ts)

private def member : Read (String × Ty) := fun ts => do
  let (ty,.name id :: tail) ← ctype ts | none
  let (ty,rest) ← match tail with
    | .symbol ";" :: rest => some (ty,rest)
    | .symbol "[" :: .number n :: .symbol "]" :: .symbol ";" :: rest => do
      guard (n > 0)
      some (Ty.array ty n,rest)
    | _ => none
  return ((id,ty),rest)

/-- With a byte tag and word-only arms, each tuple begins at offset 8. -/
private def wordChoice : Read (String × Layout) := fun ts => do
  let .name "uint8_t" :: .name "tag" :: .symbol ";" :: .name "union" :: .symbol "{" :: tail := ts | none
  let (rows,.name id :: .symbol ";" :: rest) ← MemberParser.arms tail | none
  guard (!rows.isEmpty && rows.all fun row => row.all (· == "uint64_t"))
  let mut fs := #[Field.mk "tag" .u8 0]
  let mut size := 8
  for row in rows do
    for i in [:row.length] do
      fs := fs.push ⟨memberName (fs.size-1),.u64,8*(1+i)⟩
    size := max size (8*(1+row.length))
  return ((id,⟨size,8,.record id fs.toList⟩),rest)

def typedef (seen : Types) : Read (String × Layout) := fun ts => do
  let .name "typedef" :: ts := ts | none
  if let .name "struct" :: .symbol "{" :: ts := ts then
    if let some grouped := wordChoice ts then return grouped
    let (fs,.symbol "}" :: .name id :: .symbol ";" :: rest) := Scalar.TokenReader.many member ts | none
    return ((id,← seen.record id fs),rest)
  let (ty,.name id :: .symbol ";" :: rest) ← ctype ts | none
  return ((id,← seen.layout ty),rest)

def group : Nat → Types → Tokens → Types × Tokens
  | 0,seen,ts => (seen,ts)
  | n+1,seen,ts =>
    if let some (entry,rest) := typedef seen ts then group n (entry::seen) rest else (seen,ts)

end Vive.C.Storage.Parser

