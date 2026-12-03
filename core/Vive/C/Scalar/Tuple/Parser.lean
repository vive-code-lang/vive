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

private structure Signature where
  name : String
  inputs : List Variable
  outputs : List Variable

private def signature (decl : Option ResultType) (ts : Tokens) : Option (Signature × Tokens) := do
  let ts := match ts with
    | .name "static" :: .name "inline" :: rest => rest
    | _ => ts
  match decl with
  | none =>
    let (name,params,.symbol "{" :: rest) ← boolSignature .ordinary ts | none
    let (xs,ys) := params.span (!·.pointer)
    guard (ys.all (·.pointer))
    return (⟨name,xs,ys⟩,rest)
  | some result =>
    let .name "struct" :: .name tag :: rest := ts | none
    let (name,xs,.symbol "{" :: rest) ← functionHead .valueOnly rest | none
    guard (tag == result.tag && result.macroName == "VV_RESULT_TYPE_" ++ name)
    return (⟨name,xs,result.fields⟩,rest)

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

private def addresses : List Variable → Tokens → Option Tokens
  | [last], .symbol "&" :: .name id :: .symbol ")" :: rest => do
    guard (last.name == id)
    return rest
  | v :: vs, .symbol "&" :: .name id :: .symbol "," :: rest => do
    guard (v.name == id)
    addresses vs rest
  | _,_ => none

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
def parse (text : String) : Option TupleAdapter := do
  let (decl,ts) ← declaration text
  let (sig,ts) ← signature decl ts
  let inputs := sig.inputs.map Variable.name
  let outputs := sig.outputs.map Variable.name
  let (tests,ts) := if decl.isNone then checks {names := inputs} ts else ([],ts)
  let (regions,ts) := if decl.isNone then ranges outputs ts.length ts else ([],ts)
  let (vars,.name "if" :: .symbol "(" :: .symbol "!" :: .name target :: .symbol "(" :: ts) := localDecls ts | none
  guard (vars.length == sig.outputs.length)
  guard ((sig.inputs ++ sig.outputs ++ vars).all (·.ty == .u64))
  guard (Lexer.identifier target && target != sig.name)
  let names := target :: inputs ++ (if decl.isNone then outputs else []) ++ vars.map Variable.name
  guard (("vv_byte_range_valid" :: "vv_byte_ranges_overlap" :: names).Nodup)
  let (passed,ts) ← arguments sig.inputs ts
  let .symbol ")" :: ts ← addresses vars ts | none
  let ts ← decline decl ts
  guard (publication decl sig.outputs vars ts)
  return ⟨sig.name,passed,outputs,decl.map (·.tag),tests,regions,target⟩

end Parser.Tuple
end Vive.C.Scalar
