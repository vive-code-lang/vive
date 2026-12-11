-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Values
import Vive.C.Scalar.Expressions

/-! Read a block-local static array of constant integers. Convert each
    decimal initializer to the element type before indexing the array. -/

namespace Vive.C.Scalar.Parser

private def number : Token → Option Nat
  | .number n => if n < 2^63 then some n else none
  | .unsigned n => if n < 2^64 then some n else none
  | _ => none

private def elements (ty : CType) (xs : Array Int) : Tokens → Option (Table × Tokens)
  | tok :: .symbol "," :: rest => do
    let n ← number tok
    elements ty (xs.push (ty.convert n)) rest
  | tok :: .symbol "}" :: .symbol ";" :: rest => do
    let n ← number tok
    return (⟨ty,xs.push (ty.convert n)⟩,rest)
  | _ => none

def staticTable (ts : Tokens) : Option (Scope × Tokens) := do
  let some ((type,name),rest) := header ts | return ({},ts)
  let ty ← CType.parse? type
  guard (Lexer.identifier name)
  let (data,rest) ← elements ty #[] rest
  return ({ tables := [(name,data)] },rest)
where
  header : TokenReader (String × String)
    | .name "static" :: .name "const" :: .name type :: .name name ::
        .symbol "[" :: .symbol "]" :: .symbol "=" :: .symbol "{" :: rest => some ((type,name),rest)
    | _ => none

end Vive.C.Scalar.Parser
