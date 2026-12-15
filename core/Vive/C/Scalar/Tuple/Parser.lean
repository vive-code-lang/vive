-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter.Parser
import Vive.C.Reader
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

@[inline] private def resultHead (d : ResultType) (kind : String) : Tokens → Option Tokens
  | .name "return" :: .symbol "(" :: .name "struct" :: .name tag :: .symbol ")" :: .symbol "{" ::
      .symbol "." :: .name key :: .symbol "=" :: .name "true" :: ts =>
      if key == kind && tag == d.tag then some ts else none
  | _ => none

@[inline] private def field (dst tmp : Variable) : Tokens → Option Tokens
  | .symbol "," :: .symbol "." :: .name key :: .symbol "=" :: .name src :: ts =>
      if key == dst.name && src == tmp.name then some ts else none
  | _ => none

def decline : Option ResultType → Tokens → Option Tokens
  | none, ts => falseReturn ts
  | some d, .name "return" :: .symbol "(" :: .name "struct" :: .name tag :: .symbol ")" ::
      .symbol "{" :: .number 0 :: .symbol "}" :: .symbol ";" :: rest => do
    guard (d.tag == tag)
    return rest
  | _,_ => none

/-- A designated refusal can omit members, which C zeroes. Explicit
    members must follow declaration order in C++. -/
private def errorFields : List Variable → List Variable → Nat → Read (List (Option Nat))
  | p::ps,v::vs,i,ts => do
    let (slot,tail) := match field p v ts with
      | some tail => (some i,tail)
      | none => (none,ts)
    let (fields,tail) ← errorFields ps vs (i+1) tail
    return (slot::fields,tail)
  | _,_,_,.symbol "}" :: .symbol ";" :: ts => some ([],ts)
  | _,_,_,_ => none

def failure (result : Option ResultType) (start : Nat) (locals : List Variable) :
    Read (Option (List (Option Nat))) := fun ts => do
  let some ty := result.filter (·.refused) | return (none,← decline result ts)
  let tail ← resultHead ty "refused" ts
  let (fields,tail) ← errorFields ty.fields locals start tail
  return (some fields,tail)

private def extent (names : List String) : Read Nat := do
  let ptr ← Read.named
  Read.equal (Read.after ", sizeof *" Read.named) ptr
  liftM (names.idxOf? ptr)

private def footprint (names : List String) : Read RangeTest := do
  if ← Read.accept "!vv_byte_range_valid(" then return .valid (← extent names <* Read.skip ")")
  let (i,j) ← Read.after "vv_byte_ranges_overlap(" (TokenReader.argumentPair (extent names))
  return .apart i j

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

private def fields : List Variable → List Variable → Tokens → Bool
  | p::ps,v::vs,ts => (field p v ts).any (fields ps vs)
  | _,_,[.symbol "}",.symbol ";",.symbol "}"] => true
  | _,_,_ => false

/-- Match each staged local to its destination in a returning wrapper. -/
def publication (decl : Option ResultType) (outputs locals : List Variable) (ts : Tokens) :=
  match decl with
  | none => stores (outputs.zip locals) ts
  | some ty => (resultHead ty "ok" ts).any (fields ty.fields locals)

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
  let (tests,ts) := if tests.isEmpty && !regions.isEmpty then checks {names := inputs} ts else (tests,ts)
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
