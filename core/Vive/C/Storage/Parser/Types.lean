-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.TokenReader
import Vive.C.Storage.Layout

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

def typedef (seen : Types) : Read (String × Layout) := fun ts => do
  let .name "typedef" :: ts := ts | none
  if let .name "struct" :: .symbol "{" :: ts := ts then
    let (fs,.symbol "}" :: .name id :: .symbol ";" :: rest) := Scalar.TokenReader.many member ts | none
    return ((id,← seen.record id fs),rest)
  let (ty,.name id :: .symbol ";" :: rest) ← ctype ts | none
  return ((id,← seen.layout ty),rest)

def group : Nat → Types → Tokens → Types × Tokens
  | 0,seen,ts => (seen,ts)
  | n+1,seen,ts =>
    if let some (entry,rest) := typedef seen ts then group n (entry::seen) rest else (seen,ts)

end Vive.C.Storage.Parser
