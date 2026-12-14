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
open Read

/-- The loop test and increment must refer to the identifier bound
    by the initializer. The bound is an unsuffixed decimal literal. -/
def control : Read (String × Nat) := do
  let id ← after "for (size_t" named
  guard (Scalar.Lexer.identifier id && id == (← after "= 0;" named))
  let n ← after "<" number
  guard (n < 2^63 && id == (← after "; ++" named))
  skip ")"
  return (id,n)

private def many (parse : Read α) : Fuel → Read (Series α)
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

def series (parse : Read α) (ts : Tokens) := many parse (.tokens 1 1 ts) ts

def inspection : Read Inspection := do
  let ty ← after "{" named
  let m ← after "value;" move
  let checks ← Read.many predicate
  skip "}"
  return ⟨ty,m,checks⟩

def validation (parse : Read α) : Read (Option (Validation α)) := do
  unless ← accept "{ bool valid = true;" do return none
  let checks ← series parse
  let no ← target "if (!valid)"
  skip "}"
  return some ⟨checks,no⟩

def indexed : Read Guard := do
  let idx ← after "if (" operand
  unless ← accept ">=" do
    guard ((← after "+ UINT64_C(1) == 0 ||" operand) = idx)
    skip "+ UINT64_C(1) >"
  return ⟨⟨← field "len",idx⟩,← target ")"⟩

def publication : Read Publication := do
  let dst ← exterior
  let ty ← after "= VV_LITERAL(" named
  skip ") {"
  return ⟨dst,ty⟩

end Parser

end Vive.C.Objects
