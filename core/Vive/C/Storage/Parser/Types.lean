-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Lexer
import Vive.C.Storage.Layout

/-! Read the typedef prefix of a group of C declarations. A worker's
generated nominal names resolve only through the declarations in its
own translation unit. Type aliases are processed in source order. -/
namespace Vive.C.Storage.Parser
open Scalar (Tokens)

abbrev Read (α : Type) := Tokens → Option (α × Tokens)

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

private def members : Nat → Read (List (String × Ty))
  | _,.symbol "}" :: rest => some ([],rest)
  | n+1,ts => do
    let (ty,.name id :: tail) ← ctype ts | none
    let (ty,rest) ← match tail with
      | .symbol ";" :: rest => some (ty,rest)
      | .symbol "[" :: .number n :: .symbol "]" :: .symbol ";" :: rest => do
        guard (n > 0)
        some (Ty.array ty n,rest)
      | _ => none
    let (fs,rest) ← members n rest
    return ((id,ty)::fs,rest)
  | 0,_ => none

def typedef (seen : Types) : Read (String × Layout)
  | .name "typedef" :: .name "struct" :: .symbol "{" :: ts => do
    let (fs,.name id :: .symbol ";" :: rest) ← members ts.length ts | none
    return ((id,← seen.record id fs),rest)
  | .name "typedef" :: ts => do
    let (ty,.name id :: .symbol ";" :: rest) ← ctype ts | none
    return ((id,← seen.layout ty),rest)
  | _ => none

def group : Nat → Types → Tokens → Types × Tokens
  | 0,seen,ts => (seen,ts)
  | n+1,seen,ts =>
    if let some (entry,rest) := typedef seen ts then group n (entry::seen) rest else (seen,ts)

end Vive.C.Storage.Parser
