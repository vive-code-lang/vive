-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.MemberNames
import Vive.C.Scalar.Lexer

/-! Native tuple fields use successive ordinals across all union arms. -/
namespace Vive.C.MemberParser
open Scalar (Tokens)

def row (start : Nat) (ts : Tokens) : Option (List String × Tokens) := scan start [] ts
where
  scan (i : Nat) (acc : List String) : Tokens → Option (List String × Tokens)
    | .name ty :: .name field :: .symbol ";" :: rest =>
      if field == memberName i then scan (i+1) (ty :: acc) rest else none
    | .symbol "}" :: rest => if acc.isEmpty then none else some (acc.reverse,rest)
    | _ => none

def arms (ts : Tokens) : Option (List (List String) × Tokens) := scan ts.length 0 ts
where
  scan : Nat → Nat → Tokens → Option (List (List String) × Tokens)
    | _,_,.symbol "}" :: .symbol ";" :: .symbol "}" :: rest => some ([],rest)
    | n+1,i,.name "struct" :: .symbol "{" :: rest => do
      let (fields,.symbol ";" :: rest) ← row i rest | none
      let (tail,rest) ← scan n (i+fields.length) rest
      return (fields :: tail,rest)
    | _,_,_ => none

end Vive.C.MemberParser

