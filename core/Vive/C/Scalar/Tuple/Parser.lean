-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter

/-!
# C wrappers for tuples of unsigned words

The wrapper receives the inputs by value. It declares a fresh local
for every output and passes their addresses to a boolean worker.
It returns a struct or writes the result pointers in parameter order.
The grammar checks every binding from the signature to the call and
from the call to its publication sites.
-/
namespace Vive.C.Scalar

inductive RangeTest where
  | valid (i : Nat)
  | apart (i j : Nat)
  deriving DecidableEq, Repr

/-- The public wrapper's branch after a worker returns. A worker
with an explicit fault code succeeds exactly on status one. -/
inductive StatusTest where
  | nonzero | one
  deriving DecidableEq, Repr

def StatusTest.accepts (t : StatusTest) (status : Int) :=
  match t with
  | .nonzero => status != 0
  | .one => status == 1

theorem StatusTest.boolean (test : StatusTest) (ok : Bool) : test.accepts (if ok then 1 else 0) = ok := by
  cases test <;> cases ok <;> rfl

structure TupleAdapter where
  name : String
  inputs : List Variable
  outputs : List String
  resultType : Option String
  checks : List Expr
  ranges : List RangeTest
  target : String
  deriving DecidableEq, Repr

namespace Parser.Tuple

structure ResultType where
  macroName : String
  tag : String
  fields : List Variable

/-- Parse the declaration guarded by the same macro in the header
and implementation. Its fields are the initializer's destinations. -/
def declaration (text : String) : Option (Option ResultType × Tokens) := do
  match text.splitOn "\n" with
  | first :: second :: rest =>
    if !first.startsWith "#ifndef " then return (none,← Lexer.functionTokens text)
    let macroName := first.drop 8
    guard (second == "#define " ++ macroName)
    let (header, "#endif" :: body) := rest.span (· != "#endif") | none
    let tokens ← Lexer.tokenize (String.intercalate "\n" header)
    let .name "struct" :: .name tag :: .symbol "{" :: .name "bool" :: .name "ok" :: .symbol ";" :: rest := tokens | none
    let (fields,[.symbol "}", .symbol ";"]) := localDecls rest | none
    guard (Lexer.identifier tag && decide (("ok" :: fields.map Variable.name).Nodup))
    return (some ⟨macroName,tag,fields⟩, ← Lexer.functionTokens (String.intercalate "\n" body))
  | _ => return (none, ← Lexer.functionTokens text)

/-- Read the public declaration using the parameter grammar for this
interface. A struct result must be the one guarded for this symbol. -/
def functionWith (parameter : Tokens → Option (α × Tokens)) (text : String) :
    Option (Option ResultType × String × List α × Tokens) := do
  let (result,ts) ← declaration text
  let ts := match ts with | .name "static" :: .name "inline" :: tail => tail | _ => ts
  let ts ← match result,ts with
    | none,.name "bool" :: tail => some tail
    | some d,.name "struct" :: .name tag :: tail => if d.tag == tag then some tail else none
    | _,_ => none
  let (name,params,.symbol "{" :: ts) ← functionHeadWith parameter ts | none
  if let some d := result then guard (d.macroName == "VV_RESULT_TYPE_" ++ name)
  return (result,name,params,ts)

def decline : Option ResultType → Tokens → Option Tokens
  | none, .name "return" :: .name "false" :: .symbol ";" :: rest => some rest
  | some d, .name "return" :: .symbol "(" :: .name "struct" :: .name tag :: .symbol ")" ::
      .symbol "{" :: .number 0 :: .symbol "}" :: .symbol ";" :: rest => do
    guard (d.tag == tag)
    return rest
  | _,_ => none

private def extent (names : List String) : Tokens → Option (Nat × Tokens)
  | .name ptr :: .symbol "," :: .name "sizeof" :: .symbol "*" :: .name obj :: rest => do
    guard (ptr == obj)
    return (← names.idxOf? ptr,rest)
  | _ => none

private def footprint (names : List String) : Tokens → Option (RangeTest × Tokens)
  | .symbol "!" :: .name "vv_byte_range_valid" :: .symbol "(" :: tail => do
    let (i,rest) ← extent names tail
    return (.valid i,rest)
  | .name "vv_byte_ranges_overlap" :: .symbol "(" :: tail => do
    let (i,.symbol "," :: tail) ← extent names tail | none
    let (j,rest) ← extent names tail
    return (.apart i j,rest)
  | _ => none

private def ranges (names : List String) : Nat → Tokens → List RangeTest × Tokens
  | k+1, ts@(.name "if" :: .symbol "(" :: rest) =>
    match footprint names rest with
    | some (test, .symbol ")" :: .symbol ")" :: .name "return" :: .name "false" :: .symbol ";" :: tail) =>
      let (checks,tail) := ranges names k tail
      (test :: checks,tail)
    | _ => ([],ts)
  | _,ts => ([],ts)

structure Call where
  staged : List Variable
  target : String
  actuals : List Actual
  status : StatusTest

def caller (ts : Tokens) : Option (Call × Tokens) := do
  let (staged,.name "if" :: .symbol "(" :: ts) := localDecls ts | none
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

private def stores : List (Variable × Variable) → Tokens → Bool
  | [], [.name "return",.name "true",.symbol ";",.symbol "}"] => true
  | (out,tmp) :: rows, .symbol "*" :: .name ptr :: .symbol "=" :: .name src :: .symbol ";" :: rest =>
    ptr == out.name && src == tmp.name && stores rows rest
  | _,_ => false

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
def signature (text : String) := functionWith (variable? .ordinary) text

def body (decl : Option ResultType) (name : String) (params : List Variable) (ts : Tokens) : Option TupleAdapter := do
  let (xs,ptrs) := params.span (!·.pointer)
  guard (ptrs.all (·.pointer) && (decl.isNone || ptrs.isEmpty))
  let ys := decl.elim ptrs ResultType.fields
  let inputs := xs.map Variable.name
  let outputs := ys.map Variable.name
  let (tests,ts) := if decl.isNone then checks {names := inputs} ts else ([],ts)
  let (regions,ts) := if decl.isNone then ranges outputs ts.length ts else ([],ts)
  let (call,ts) ← caller ts
  let vars := call.staged
  guard (vars.length == ys.length && (xs ++ ys ++ vars).all (·.ty == .u64))
  guard (call.target != name && call.status == .nonzero && call.supplied inputs)
  let names := call.target :: inputs ++ (ptrs ++ vars).map Variable.name
  guard (("vv_byte_range_valid" :: "vv_byte_ranges_overlap" :: names).Nodup)
  let passed := xs.zipWith (fun v arg => {v with pointer := arg.pointer}) call.actuals
  guard (publication decl ys vars (← decline decl ts))
  return ⟨name,passed,outputs,decl.map (·.tag),tests,regions,call.target⟩

def parse (text : String) : Option TupleAdapter := do
  let (decl,name,params,ts) ← signature text
  body decl name params ts

end Parser.Tuple
end Vive.C.Scalar
