-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Program

/-!
# A public C function with one scalar output

The input variables are passed to the worker in declaration order by
value or by address. The function takes a separate output pointer. It
passes the address of a fresh local to the worker and copies that local
to the caller's object on success. The parser checks these binding sites
before assigning positions to the inputs and output.

In this fragment, each addressed parameter and local of the worker has
distinct automatic storage. Its contents are indexed by variable position.
A pointer actual designates the corresponding object in the wrapper.
The result pointer designates an object in the caller's separate store.
-/
namespace Vive.C.Scalar

structure Adapter where
  name : String
  /-- The pointer flag describes passing a by-value input to the worker by address. -/
  inputs : List Variable
  result : CType
  checks : List Expr
  target : String
  deriving Repr, DecidableEq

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

def Variable.mode (v : Variable) := (v.ty, v.pointer)

abbrev Adapter.Calls (a : Adapter) (w : Worker B) :=
  a.target = w.name ∧ w.params.map Variable.mode = a.inputs.map Variable.mode ++ [(a.result, true)]

@[simp] def lookupInputs (inputs : List Variable) (xs : List Int) : Lookup
  | .temp i => (inputs[i]?).map fun v => ⟨v.ty, xs[i]?, true⟩
  | .outer _ => none

def Adapter.lookup (a : Adapter) (xs : List Int) : Lookup := lookupInputs a.inputs xs

/-- Tests execute left to right and the first true test refuses the call. -/
def admitted (get : Lookup) : List Expr → Option Bool
  | [] => some true
  | test :: tests => do
    let v ← test.eval get
    if v.val == 0 then admitted get tests else some false

/-- Both private and external stores have typed objects. The success
    path reads the staged local and writes one object through the pointer. -/
def Adapter.publish (a : Adapter) (dest : Nat) (caller work : Store) : Option Store := do
  let field ← work a.inputs.length
  let n ← field.contents
  let old ← caller dest
  guard (old.ty == a.result && field.ty == a.result && old.writable)
  return put caller dest ⟨a.result, some (a.result.convert n), true⟩

def Adapter.finish (a : Adapter) (dest : Nat) (caller : Store) : Status → Status
  | .returned false _ => .returned false caller
  | .returned true work =>
    match a.publish dest caller work with
    | some store => .returned true store
    | none => .undefined
  | other => other

/-- A preflight either returns immediately or initializes the worker frame. -/
def Adapter.start (a : Adapter) (w : Worker B) (xs : List Int) (caller : Store) : Except Status Store :=
  if a.Calls w then
    match admitted (a.lookup xs) a.checks with
    | none => .error .undefined
    | some false => .error (.returned false caller)
    | some true => .ok (w.storage xs)
  else .error .undefined

/-- Execute one modeled wrapper call. Inputs are the mathematical values
    of its C parameters after argument conversion. Fuel counts worker blocks. -/
def Adapter.invoke (a : Adapter) (w : Worker) (xs : List Int) (dest : Nat) (caller : Store) (fuel : Nat)
    (texts : List String := []) (read := Worker.resolve texts) : Status :=
  match a.start w xs caller with
  | .error status => status
  | .ok initial => a.finish dest caller (Program.inUnit texts w fuel initial read)

def runExport (wrapper worker : String) (xs : List Int) (dest : Nat) (caller : Store) (fuel : Nat)
    (texts : List String := []) (read := Parser.parseWorker) : Status :=
  match Parser.parseAdapter wrapper, read worker with
  | some a, some w => a.invoke w xs dest caller fuel texts (Worker.resolveWith read texts)
  | _, _ => .undefined

end Vive.C.Scalar
