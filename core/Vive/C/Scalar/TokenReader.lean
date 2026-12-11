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

/-- Read the last two arguments of a call through its closing parenthesis. -/
def argumentPair (read : TokenReader α) : TokenReader (α × α) := fun ts => do
  let (x,.symbol "," :: ts) ← read ts | none
  let (y,.symbol ")" :: rest) ← read ts | none
  return ((x,y),rest)

/-- Read one item. After a comma, the continuation decides whether the
    final separator can precede the closing delimiter. -/
@[inline] def commaSep (close : String) (cons : α → β → β) (empty : β)
    (read : TokenReader α) (more : TokenReader β) : TokenReader β := fun ts => do
  let (x,.symbol sep :: rest) ← read ts | none
  if sep == close then return (cons x empty,rest)
  guard (sep == ",")
  let (xs,rest) ← more rest
  return (cons x xs,rest)

/-- Read a nonempty comma-separated list through its closing delimiter. -/
def commaList (close : String) (read : TokenReader α) : TokenReader (List α) := fun ts =>
  go (.length ts) ts
where
  go : Fuel → TokenReader (List α)
    | .done, _ => none
    | .more next, ts => commaSep close List.cons [] read (fun rest => go (next ()) rest) ts

abbrev parameters (read : TokenReader α) := commaList ")" read

/-- Prototypes and definitions spell an empty parameter list `void`. -/
def formals (read : TokenReader α) : TokenReader (List α)
  | .name "void" :: .symbol ")" :: rest => some ([],rest)
  | ts => parameters read ts

/-- Calls can have an empty argument list. -/
def arguments (read : TokenReader α) : TokenReader (List α)
  | .symbol ")" :: rest => some ([],rest)
  | ts => parameters read ts

end TokenReader
end Vive.C.Scalar
