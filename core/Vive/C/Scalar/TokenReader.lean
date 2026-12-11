-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Fuel
import Vive.C.Scalar.Lexer

namespace Vive.C.Scalar

/-- A successful read returns a value and the unconsumed token suffix. -/
abbrev TokenReader := StateT Tokens Option

namespace TokenReader

/-- Stop at the first token sequence that does not match. -/
def collect (read : TokenReader α) : Fuel → Tokens → List α × Tokens
  | .done,ts => ([],ts)
  | .more next,ts =>
    match read ts with
    | none => ([],ts)
    | some (a,rest) =>
      let (more,tail) := collect read (next ()) rest
      (a::more,tail)

def many (read : TokenReader α) (ts : Tokens) := collect read (.length ts) ts

/-- Read a nonempty comma-separated list through its closing parenthesis. -/
def parameters (read : TokenReader α) : TokenReader (List α) := fun ts =>
  go (.length ts) ts
where
  go : Fuel → TokenReader (List α)
    | .done, _ => none
    | .more next, ts => do
      let (param, rest) ← read ts
      match rest with
      | .symbol ")" :: tail => return ([param], tail)
      | .symbol "," :: tail =>
        let (params, tail) ← go (next ()) tail
        return (param :: params, tail)
      | _ => none

/-- Calls can have an empty argument list. Function definitions spell it `void`. -/
def arguments (read : TokenReader α) : TokenReader (List α)
  | .symbol ")" :: rest => some ([],rest)
  | ts => parameters read ts

end TokenReader
end Vive.C.Scalar
