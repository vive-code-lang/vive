-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Operands

namespace Vive.C.Objects

/-- Either spelling of the checked view predicate takes the same edge. -/
theorem past_end (i n : UInt64) : (i + 1 = 0 ∨ n < i + 1) ↔ n ≤ i := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_add]
  change ((i.toNat + 1) % (2^64) = 0 ∨ n.toNat < (i.toNat + 1) % (2^64)) ↔ n.toNat ≤ i.toNat
  have hi := i.toNat_lt
  have hn := n.toNat_lt
  omega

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

private def many (parse : Reader α) : Fuel → Reader (Series α)
  | .done,_ => none
  | .more next,ts => do
    let loop := match ts with
      | .name "VV_UNROLL_COPY" :: .symbol "(" :: .symbol ")" :: rest => rest
      | _ => ts
    if let some ((id,count),.symbol "{" :: rest) := control loop then
      let (body,.symbol "}" :: rest) ← many parse (next ()) rest | none
      let (more,rest) ← many parse (next ()) rest
      return (.loop id count body :: more,rest)
    if let some (x,rest) := parse ts then
      let (more,rest) ← many parse (next ()) rest
      return (.once x :: more,rest)
    return ([],ts)

def series (parse : Reader α) (ts : Tokens) := many parse (.tokens 1 1 ts) ts

private def comparisons : Fuel → Reader (List Predicate)
  | .done,_ => none
  | .more next,ts => do
    if let some (c,rest) := predicate ts then
      let (cs,rest) ← comparisons (next ()) rest
      return (c :: cs,rest)
    return ([],ts)

def inspection : Reader Inspection
  | .symbol "{" :: .name ty :: .name "value" :: .symbol ";" :: ts => do
    let (m,ts) ← move ts
    let (checks,.symbol "}" :: ts) ← comparisons (.tokens 1 1 ts) ts | none
    return (⟨ty,m,checks⟩,ts)
  | _ => none

def validation (parse : Reader α) : Reader (Option (Validation α)) := fun ts => do
  let some ts := ts.dropPrefix? [.symbol "{",.name "bool",.name "valid",.symbol "=",.name "true",.symbol ";"]
    | return (none,ts)
  let (checks,ts) ← series parse ts
  let ts ← ts.dropPrefix? [.name "if",.symbol "(",.symbol "!",.name "valid",.symbol ")"]
  let (no,.symbol "}" :: ts) ← jump ts | none
  return (some ⟨checks,no⟩,ts)

private def plusOne : Tokens → Option Tokens
  | .symbol "+" :: .name "UINT64_C" :: .symbol "(" :: .number 1 :: .symbol ")" :: ts => some ts
  | _ => none

private def outside (idx : Scalar.Expr) : Tokens → Option Tokens
  | .symbol ">=" :: ts => some ts
  | ts => do
    let .symbol "==" :: .number 0 :: .symbol "||" :: ts ← plusOne ts | none
    let (repeated,ts) ← operand ts
    guard (repeated = idx)
    let .symbol ">" :: ts ← plusOne ts | none
    return ts

def indexed : Reader Guard
  | .name "if" :: .symbol "(" :: ts => do
    let (idx,ts) ← operand ts
    let ts ← outside idx ts
    let (view,.symbol ")" :: ts) ← field "len" ts | none
    let (no,ts) ← jump ts
    return (⟨⟨view,idx⟩,no⟩,ts)
  | _ => none

def publication (ts : Tokens) : Option (Publication × Tokens) := do
  let (dst,.symbol "=" :: .name "VV_LITERAL" :: .symbol "(" :: .name ty :: .symbol ")" :: .symbol "{" :: ts) ← exterior ts | none
  return (⟨dst,ty⟩,ts)

end Parser

end Vive.C.Objects
