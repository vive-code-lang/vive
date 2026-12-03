-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Operands

namespace Vive.C.Objects
namespace Parser
open Scalar (Tokens)
open Scalar.Parser (jump)

/-- The loop test and increment must refer to the identifier bound
    by the initializer. The bound is an unsuffixed decimal literal. -/
def control : Reader (String × Nat)
  | .name "for" :: .symbol "(" :: .name "size_t" :: .name id :: .symbol "=" :: .number 0 :: .symbol ";" ::
    .name test :: .symbol "<" :: .number n :: .symbol ";" :: .symbol "++" :: .name inc :: .symbol ")" :: rest => do
    guard (Scalar.Lexer.identifier id && id == test && id == inc && n < 2^63)
    return ((id,n),rest)
  | _ => none

private def many (parse : Reader α) : Nat → Reader (Series α)
  | 0,_ => none
  | n+1,ts => do
    if let some ((id,count),.symbol "{" :: rest) := control ts then
      let (body,.symbol "}" :: rest) ← many parse n rest | none
      let (more,rest) ← many parse n rest
      return (.loop id count body :: more,rest)
    if let some (x,rest) := parse ts then
      let (more,rest) ← many parse n rest
      return (.once x :: more,rest)
    return ([],ts)

def series (parse : Reader α) (ts : Tokens) := many parse (ts.length + 1) ts

private def comparisons : Nat → Reader (List Predicate)
  | 0,_ => none
  | n+1,ts => do
    if let some (c,rest) := predicate ts then
      let (cs,rest) ← comparisons n rest
      return (c :: cs,rest)
    return ([],ts)

def inspection : Reader Inspection
  | .symbol "{" :: .name ty :: .name "value" :: .symbol ";" :: ts => do
    let (m,ts) ← move ts
    let (checks,.symbol "}" :: ts) ← comparisons (ts.length+1) ts | none
    return (⟨ty,m,checks⟩,ts)
  | _ => none

def validation (parse : Reader α) : Reader (Option (Validation α))
  | .symbol "{" :: .name "bool" :: .name "valid" :: .symbol "=" :: .name "true" :: .symbol ";" :: ts => do
    let (checks,.name "if" :: .symbol "(" :: .symbol "!" :: .name "valid" :: .symbol ")" :: ts) ← series parse ts | none
    let (no,.symbol "}" :: ts) ← jump ts | none
    return (some ⟨checks,no⟩,ts)
  | ts => some (none,ts)

def indexed : Reader Guard
  | .name "if" :: .symbol "(" :: ts => do
    let (idx,.symbol ">=" :: ts) ← operand ts | none
    let (view,.symbol ")" :: ts) ← field "len" ts | none
    let (no,ts) ← jump ts
    return (⟨⟨view,idx⟩,no⟩,ts)
  | _ => none

def publication (ts : Tokens) : Option (Publication × Tokens) := do
  let (dst,.symbol "=" :: .name "VV_LITERAL" :: .symbol "(" :: .name ty :: .symbol ")" :: .symbol "{" :: ts) ← exterior ts | none
  return (⟨dst,ty⟩,ts)

end Parser

end Vive.C.Objects
