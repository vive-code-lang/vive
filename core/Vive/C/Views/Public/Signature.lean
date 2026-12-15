-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Types
import Vive.C.Views.Admission
import Vive.C.Scalar.Adapter.Signature

/-! A public view consists of a byte pointer and a size_t extent.
    Reading the signature fixes their position and mutability before
    inspecting the range tests or constructing worker descriptors. -/
namespace Vive.C.Views

inductive Input where
  | scalar (name : String)
  | flag (name : String)
  | view (edit : Bool) (data extent : String)
  deriving DecidableEq, Repr

def Input.names : Input → List String
  | .scalar id | .flag id => [id]
  | .view _ ptr count => [ptr,count]

def Input.kind : Input → Kind
  | .scalar _ => .word
  | .flag _ => .flag
  | .view w .. => .bytes w

def Kind.range? (i : Nat) : Kind → Option Region
  | .bytes w => some (.view i w)
  | _ => none

def regions (parameters : List Kind) (pointers : Nat) :=
  (parameters.zipIdx.filterMap fun (kind,i) => kind.range? i) ++ (List.range pointers).map Region.result

namespace Public
open Scalar (Tokens)
open Scalar.Parser.Tuple (ResultType)

structure Signature where
  name : String
  inputs : List Input
  outputs : List Scalar.Variable
  result : Option ResultType

namespace Parser

private abbrev Param := Sum Input Scalar.Variable

private def parameter (ts : Tokens) : Option (Param × Tokens) := do
  match ts with
  | .name "bool" :: .name id :: ts =>
    guard (Scalar.Lexer.identifier id)
    return (.inl (.flag id),ts)
  | .name "uint64_t" :: .name id :: ts =>
    guard (Scalar.Lexer.identifier id)
    return (.inl (.scalar id),ts)
  | .name "uint64_t" :: .symbol "*" :: .name id :: ts =>
    guard (Scalar.Lexer.identifier id)
    return (.inr ⟨.u64,id,true⟩,ts)
  | _ =>
    let (edit,ts) := match ts with
      | .name "const" :: ts => (false,ts)
      | _ => (true,ts)
    let .name "uint8_t" :: .symbol "*" :: .name ptr :: .symbol "," :: .name "size_t" :: .name count :: tail := ts | none
    guard (Scalar.Lexer.identifier ptr && Scalar.Lexer.identifier count)
    return (.inl (.view edit ptr count),tail)

private def splitParams : List Param → Option (List Input × List Scalar.Variable)
  | [] => some ([],[])
  | .inl i :: more => do
    let (args,out) ← splitParams more
    return (i::args,out)
  | operands => do
    let outputs ← operands.mapM fun p => match p with | .inr o => some o | _ => none
    return ([],outputs)

def declaration (text : String) : Option (Signature × Tokens) := do
  let (rtype,name,params,ts) ← Scalar.Parser.Tuple.functionWith parameter text true
  let (inputs,pointers) ← splitParams params
  match rtype with
  | none => return (⟨name,inputs,pointers,none⟩,ts)
  | some d =>
    guard (pointers.isEmpty && d.fields.all (·.ty == .u64))
    return (⟨name,inputs,d.fields,some d⟩,ts)

/-- Read a list of value inputs, spans and word pointers.
    Treating a pointer as an edit requires a matching live Core slot. -/
def editDeclaration (text : String) : Option (Signature × List (Nat × Scalar.Variable) × Tokens) := do
  let (none,name,params,ts) ← Scalar.Parser.Tuple.functionWith parameter text true | none
  let inputs := params.map fun p => p.elim id fun v => .scalar v.name
  let cells := params.zipIdx.filterMap fun (p,i) => p.elim (fun _ => none) fun v => some (i,v)
  return (⟨name,inputs,[],none⟩,cells,ts)

/-- Name an input region only when both extent operands identify that
    parameter. A result pointer uses its own pointee size. -/
def extent (s : Signature) : Tokens → Option (Region × Tokens)
  | .name ptr :: .symbol "," :: .name "sizeof" :: .symbol "*" :: .name id :: tail => do
    guard (ptr == id && s.result.isNone)
    let i ← s.outputs.findIdx? (·.name == ptr)
    return (.result i,tail)
  | .name ptr :: .symbol "," :: .name count :: tail =>
    s.inputs.zipIdx.findSome? fun
      | (.view edit p n,i) => if p == ptr && n == count then some (.view i edit,tail) else none
      | _ => none
  | _ => none

end Parser
end Public
end Vive.C.Views
