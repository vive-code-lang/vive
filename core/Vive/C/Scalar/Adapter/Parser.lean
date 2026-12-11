-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter.Syntax
import Vive.C.Scalar.Expressions
import Vive.C.Scalar.Function

/-! Read scalar wrapper declarations, guarded refusals, and staged calls.
    A scalar wrapper passes one fresh local by address and copies it to
    the result pointer only after the worker succeeds. -/
namespace Vive.C.Scalar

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

/-- Read the declaration and leave the wrapper body at its first instruction. -/
def adapterStart (text : String) : Option (String × List Variable × Tokens) := do
  let tokens ← Lexer.functionTokens text
  let tokens := match tokens with
    | .name "static" :: .name "inline" :: rest => rest
    | _ => tokens
  let (name, params, .symbol "{" :: rest) ← boolSignature .ordinary tokens | none
  return (name, params, rest)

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
  guard (out.pointer && slot.ty == out.ty && Lexer.identifier target && name != target)
  guard ((target :: slot.name :: params.map Variable.name).Nodup)
  let (passed, rest) ← arguments inputs rest
  let .symbol "&" :: .name tmp :: .symbol ")" :: .symbol ")" :: rest := rest | none
  guard (tmp == slot.name)
  guard (stores [(out,slot)] (← falseReturn rest))
  return ⟨name, passed, out.ty, checks, target⟩

/-- Read the complete function, including each refusal and both uses of
    the result local. Names in a preflight test resolve to input positions. -/
def parseAdapter (text : String) : Option Adapter := do
  let (name, params, rest) ← adapterStart text
  adapterBody name params rest

end Parser

end Vive.C.Scalar
