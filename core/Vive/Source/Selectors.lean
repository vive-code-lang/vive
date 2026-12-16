-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Targets
import Vive.Source.LayoutQuery

namespace Vive.Source

inductive OperandRole where
  | place | selector | label
  deriving DecidableEq, BEq

/-- A match alternates case tags, payload destinations and branch
    labels. Only the payload names refer to places in the current scope. -/
private def armRole (words : List String) (i : Nat) : OperandRole := Id.run do
  let before := words[i-1]?
  if before == some "->" || (words.head? == some "case" && words[i-2]? == some "->") then return .label
  if i == 2 || before == some "|" then return .selector
  if words.head? == some "match" && words[1]? == some "call" then
    -- Only the call prefix has a refusal edge. An arm named `else`
    -- after `with` or `|` can have ordinary payload destinations.
    let arms := 3 + (words.drop 3).idxOf "with"
    if i == 1 || i == arms || i == arms+1 then return .selector
    if i < arms then
      if i > 3 && before == some "else" then return .label
      if words[i]? == some "else" then return .selector
  return .place

/-- A named byte field replaces the offset and layout operands.
    Checked lines can also carry a continuation after the last operand. -/
private def namedWire (words : List String) :=
  match words.drop 4 with
  | [] | ["?"] | "else" :: _ :: _ | "->" :: _ :: _ => true
  | _ => false

/-- Positions include the opcode at zero. Targets are resolved separately. -/
def operandRole (words : List String) (index : Nat) : OperandRole :=
  let op := words.headD ""
  if op == "match" || op == "case" then armRole words index
  else
    let fixed : Bool := match op with
      | "borrow.place" | "read.place" => index ≥ 3
      | "view.project" => index ≥ 4
      | "field" | "ref.field" | "slots.exchange_field" => index == 3
      | "bytes.write" => index == (if namedWire words then 2 else 3)
      | "bytes.read" => index == (if namedWire words then 3 else 4)
      | "slice.read" => index == 4
      | "inject" | "bool-set" => index == 2
      | "tabulate" | "stage" => true
      | _ => LayoutQuery.typeOperand op index
    if fixed then .selector else .place

end Vive.Source
