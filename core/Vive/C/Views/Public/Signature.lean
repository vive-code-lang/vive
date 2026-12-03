-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Admission
import Vive.C.Scalar.Tuple.Parser

/-! A public view consists of a byte pointer and a size_t extent.
    Reading the signature fixes their position and mutability before
    inspecting the range tests or constructing worker descriptors. -/
namespace Vive.C.Views

inductive Kind where
  | word
  | bytes (edit : Bool)
  deriving DecidableEq, Repr

def descriptor (edit : Bool) := if edit then "vv_mutbytes" else "vv_bytes"

inductive Input where
  | scalar (name : String)
  | view (edit : Bool) (data extent : String)
  deriving DecidableEq, Repr

def Input.names : Input → List String
  | .scalar id => [id]
  | .view _ ptr count => [ptr,count]

def Input.kind : Input → Kind
  | .scalar _ => .word
  | .view w .. => .bytes w

def Kind.range? (i : Nat) : Kind → Option Region
  | .word => none
  | .bytes w => some (.view i w)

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
  let (rtype,ts) ← Scalar.Parser.Tuple.declaration text
  let ts := match ts with | .name "static" :: .name "inline" :: tail => tail | _ => ts
  let ts ← match rtype,ts with
    | none,.name "bool" :: tail => some tail
    | some d,.name "struct" :: .name tag :: tail => if d.tag == tag then some tail else none
    | _,_ => none
  let (name,params,.symbol "{" :: ts) ← Scalar.Parser.functionHeadWith parameter ts | none
  let (inputs,pointers) ← splitParams params
  match rtype with
  | none => return (⟨name,inputs,pointers,none⟩,ts)
  | some d =>
    guard (d.macroName == "VV_RESULT_TYPE_" ++ name && pointers.isEmpty && d.fields.all (·.ty == .u64))
    return (⟨name,inputs,d.fields,some d⟩,ts)

/-- Name an input region only when both extent operands identify that
    parameter. A result pointer uses its own pointee size. -/
def extent (s : Signature) : Tokens → Option (Region × Tokens)
  | .name ptr :: .symbol "," :: .name "sizeof" :: .symbol "*" :: .name id :: tail => do
    guard (ptr == id && s.result.isNone)
    let i ← (s.outputs.map Scalar.Variable.name).idxOf? ptr
    return (.result i,tail)
  | .name ptr :: .symbol "," :: .name count :: tail =>
    s.inputs.zipIdx.findSome? fun
      | (.view edit p n,i) => if p == ptr && n == count then some (.view i edit,tail) else none
      | _ => none
  | _ => none

end Parser
end Public
end Vive.C.Views
