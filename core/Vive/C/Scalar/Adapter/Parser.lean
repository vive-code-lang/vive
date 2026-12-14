-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter.Signature
import Vive.C.Scalar.Adapter.Syntax
import Vive.C.Scalar.Expressions

/-! Read scalar wrapper declarations, guarded refusals, and staged calls.
    A scalar wrapper passes one fresh local by address and copies it to
    the result pointer only after the worker succeeds. -/
namespace Vive.C.Scalar

/-- The scalar ABI widens a staged Boolean to a word on publication. -/
def CType.published : CType → CType
  | .boolean => .u64
  | t => t

namespace Parser

def falseReturn (ts : Tokens) : Option Tokens := ts.dropPrefix? [.name "return",.name "false",.symbol ";"]

/-- Stop at the first statement that is not a refusal of this kind. -/
def refusals (condition : TokenReader α) := TokenReader.many fun ts => do
  let .name "if" :: .symbol "(" :: ts := ts | none
  let (test,.symbol ")" :: ts) ← condition ts | none
  return (test,← falseReturn ts)

/-- Read the initial sequence of scalar guards returning false on rejection. -/
def checks (scope : Scope) := refusals (expression scope)

/-- Check the ordered copies out of staged locals and the final success return. -/
def stores : List (Variable × Variable) → Tokens → Bool
  | [], [.name "return",.name "true",.symbol ";",.symbol "}"] => true
  | (out,tmp) :: rows, .symbol "*" :: .name ptr :: .symbol "=" :: .name src :: .symbol ";" :: rest =>
    ptr == out.name && src == tmp.name && stores rows rest
  | _,_ => false

/-- Match each input to its worker argument, followed by the result arguments. -/
def arguments : List Variable → Tokens → Option (List Variable × Tokens)
  | [], ts => some ([], ts)
  | v :: xs, ts => do
    let (pointer, ts) := match ts with
      | .symbol "&" :: rest => (true, rest)
      | _ => (false, ts)
    let .name name :: .symbol "," :: rest := ts | none
    guard (v.name == name && !v.pointer)
    let (args, ts) ← arguments xs rest
    return ({v with pointer} :: args, ts)

/-- A wrapper stages its results in locals and tests the worker's status. -/
def stagedCall : TokenReader (List Variable) := fun ts => do
  let (slots,.name "if" :: .symbol "(" :: rest) := localDecls ts | none
  return (slots,rest)

private def singleResult : TokenReader (Variable × String) := fun ts => do
  let ([slot],.symbol "!" :: .name target :: .symbol "(" :: rest) ← stagedCall ts | none
  return ((slot,target),rest)

/-- Resolve the positional inputs, staged result and output pointer. -/
def adapterBody (name : String) (params : List Variable) (rest : Tokens) : Option Adapter := do
  let out :: rev := params.reverse | none
  let inputs := rev.reverse
  let (checks, rest) := checks {names := inputs.map Variable.name} rest
  let ((slot,target),rest) ← singleResult rest
  guard (out.pointer && slot.ty.published == out.ty && Lexer.identifier target && name != target)
  guard (allDistinct (target :: slot.name :: params.map Variable.name))
  let (passed, rest) ← arguments inputs rest
  let .symbol "&" :: .name tmp :: .symbol ")" :: .symbol ")" :: rest := rest | none
  guard (tmp == slot.name)
  guard (stores [(out,slot)] (← falseReturn rest))
  return ⟨name, passed, slot.ty, checks, target⟩

/-- Read the complete function, including each refusal and both uses of
    the result local. Names in a preflight test resolve to input positions. -/
def parseAdapter (text : String) : Option Adapter := do
  let (name, params, rest) ← adapterStart text
  let adapter ← adapterBody name params rest
  -- This model writes the staged type directly. The mixed numeric
  -- adapter models conversion to the host carrier.
  guard (adapter.result == adapter.result.published)
  return adapter

end Parser

end Vive.C.Scalar
