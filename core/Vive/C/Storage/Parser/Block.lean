-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Parser.Expression
import Vive.C.Scalar.Parser

namespace Vive.C.Storage.Parser
open Scalar (Tokens)
open Scalar.Parser (jump)

def action : Read Action
  | .name "if" :: .symbol "(" :: ts => do
    let (x,.symbol ")" :: ts) ← expression ts | none
    let (next,ts) ← jump ts
    return (.branch x next,ts)
  | ts => do
    let (x,ts) ← expression ts
    match ts with
    | .symbol ";" :: rest => return (.discard x,rest)
    | .symbol "=" :: tail =>
      let (y,.symbol ";" :: tail) ← expression tail | none
      return (.assign x y,tail)
    | _ => none

private def actions : Nat → Read Block
  | 0,_ => none
  | k+1,ts => do
    if let some (next,ts) := jump ts then return (⟨[],next⟩,ts)
    let (x,rest) ← action ts
    let (b,rest) ← actions k rest
    return ({b with actions := x::b.actions},rest)

def block (ts : Tokens) : Option (Block × Tokens) := actions ts.length ts

end Vive.C.Storage.Parser
