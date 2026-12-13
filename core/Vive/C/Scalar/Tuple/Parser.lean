-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter.Parser
import Vive.C.Scalar.Worker.Calls

/-!
# C wrappers for tuples of unsigned words

The wrapper receives the inputs by value. It declares a fresh local
for every output and passes their addresses to a boolean worker.
It returns a struct or writes the result pointers in parameter order.
The grammar checks every binding from the signature to the call and
from the call to its publication sites.
-/
namespace Vive.C.Scalar

namespace Parser.Tuple

def decline : Option ResultType → Tokens → Option Tokens
  | none, ts => falseReturn ts
  | some d, .name "return" :: .symbol "(" :: .name "struct" :: .name tag :: .symbol ")" ::
      .symbol "{" :: .number 0 :: .symbol "}" :: .symbol ";" :: rest => do
    guard (d.tag == tag)
    return rest
  | _,_ => none

/-- Designated refusal initializers can omit members. C zeroes those
    members and C++ requires assignments in declaration order. -/
private def errorFields : List (Variable × Variable) → Nat → Tokens → Option (List (Option Nat) × Tokens)
  | [],_,.symbol "}" :: .symbol ";" :: ts => some ([],ts)
  | (field,tmp) :: rest,i,ts => do
    let (slot,tail) := match ts with
      | .symbol "," :: .symbol "." :: .name key :: .symbol "=" :: .name src :: tail =>
        if key == field.name && src == tmp.name then (some i,tail) else (none,ts)
      | _ => (none,ts)
    let (fields,tail) ← errorFields rest (i+1) tail
    return (slot :: fields,tail)
  | _,_,_ => none

def failure (result : Option ResultType) (start : Nat) (locals : List Variable) (ts : Tokens) :
    Option (Option (List (Option Nat)) × Tokens) := do
  let some ty := result.filter (·.refused) | return (none,← decline result ts)
  let .name "return" :: .symbol "(" :: .name "struct" :: .name tag :: .symbol ")" ::
      .symbol "{" :: .symbol "." :: .name "refused" :: .symbol "=" :: .name "true" :: rest := ts | none
  guard (tag == ty.tag)
  let (fields,tail) ← errorFields (ty.fields.zip locals) start rest
  return (some fields,tail)

private def extent (names : List String) : Tokens → Option (Nat × Tokens)
  | .name ptr :: .symbol "," :: .name "sizeof" :: .symbol "*" :: .name obj :: rest => do
    guard (ptr == obj)
    return (← names.idxOf? ptr,rest)
  | _ => none

private def footprint (names : List String) : TokenReader RangeTest
  | .symbol "!" :: .name "vv_byte_range_valid" :: .symbol "(" :: tail => do
    let (i,.symbol ")" :: rest) ← extent names tail | none
    return (.valid i,rest)
  | .name "vv_byte_ranges_overlap" :: .symbol "(" :: tail => do
    let ((i,j),rest) ← TokenReader.argumentPair (extent names) tail
    return (.apart i j,rest)
  | _ => none

structure Call where
  staged : List Variable
  target : String
  actuals : List Actual
  status : StatusTest

def caller (ts : Tokens) : Option (Call × Tokens) := do
  let (staged,ts) ← stagedCall ts
  let (status,ts) := match ts with
    | .symbol "!" :: rest => (StatusTest.nonzero,rest)
    | _ => (.one,ts)
  let (target,actuals,ts) ← callHead ts
  let tail ← match status,ts with
    | .nonzero,.symbol ")" :: rest => some rest
    | .one,.symbol "!=" :: .number 1 :: .symbol ")" :: rest => some rest
    | _,_ => none
  return (⟨staged,target,actuals,status⟩,tail)

/-- Every staged output is passed by address, in declaration order. -/
def Call.supplied (c : Call) (inputs : List String) :=
  c.actuals.map Actual.place == (inputs ++ c.staged.map Variable.name).map Place.name &&
    (c.actuals.drop inputs.length).all Actual.pointer

private def fields : List (Variable × Variable) → Tokens → Bool
  | [], [.symbol "}", .symbol ";", .symbol "}"] => true
  | (field,tmp) :: rows, .symbol "," :: .symbol "." :: .name key :: .symbol "=" :: .name src :: rest =>
    key == field.name && src == tmp.name && fields rows rest
  | _,_ => false

private def initializer (ty : ResultType) (locals : List Variable) : Tokens → Bool
  | .name "return" :: .symbol "(" :: .name "struct" :: .name tag :: .symbol ")" ::
    .symbol "{" :: .symbol "." :: .name "ok" :: .symbol "=" :: .name "true" :: rest =>
    ty.tag == tag && fields (ty.fields.zip locals) rest
  | _ => false

/-- Match each staged local to its destination in a returning wrapper. -/
def publication (decl : Option ResultType) (outputs locals : List Variable) (ts : Tokens) :=
  match decl with
  | none => stores (outputs.zip locals) ts
  | some result => initializer result locals ts

/-- Parse the complete word wrapper, binding comparison operands to
input positions and each private result local to one destination. -/
def body (decl : Option ResultType) (name : String) (params : List Variable) (ts : Tokens) : Option TupleAdapter := do
  let (xs,ptrs) := params.span (!·.pointer)
  guard (ptrs.all (·.pointer) && (decl.isNone || ptrs.isEmpty))
  let ys := decl.elim ptrs ResultType.fields
  let inputs := xs.map Variable.name
  let outputs := ys.map Variable.name
  let (tests,ts) := if decl.isNone then checks {names := inputs} ts else ([],ts)
  let (regions,ts) := if decl.isNone then refusals (footprint outputs) ts else ([],ts)
  let (call,ts) ← caller ts
  let vars := call.staged
  guard (vars.length == ys.length && (xs ++ ys ++ vars).all (·.ty == .u64))
  guard (call.target != name && call.status == .nonzero && call.supplied inputs)
  let names := call.target :: inputs ++ (ptrs ++ vars).map Variable.name
  guard (allDistinct ("vv_byte_range_valid" :: "vv_byte_ranges_overlap" :: names))
  let passed := xs.zipWith (fun v arg => {v with pointer := arg.pointer}) call.actuals
  guard (publication decl ys vars (← decline decl ts))
  return ⟨name,passed,outputs,decl.map (·.tag),tests,regions,call.target⟩

def parse (text : String) : Option TupleAdapter := do
  let (decl,name,params,ts) ← signature text
  body decl name params ts

end Parser.Tuple
end Vive.C.Scalar
