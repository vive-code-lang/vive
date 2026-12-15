-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Types
import Vive.C.Views.Admission
import Vive.C.Objects.Public.Signature

/-! A public view consists of a byte pointer and a size_t extent.
    Reading the signature fixes their position and mutability before
    inspecting the range tests or constructing worker descriptors. -/
namespace Vive.C.Views

open Objects.Public (Formal Shape)

private def kind : Shape → Option Kind
  | .number .flag => some .flag
  | .number (.integer r) => if r == Core.IntDomain.word.rep then some .word else none
  | .span edit "uint8_t" 1 1 => some (.bytes edit)
  | _ => none

def inputKinds (args : List Formal) := args.mapM (kind ∘ Formal.shape)

def wordInput (name : String) : Formal := ⟨.number (.integer Core.IntDomain.word.rep),name,none⟩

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
  inputs : List Formal
  outputs : List Scalar.Variable
  result : Option ResultType

namespace Parser

private abbrev Param := Sum Formal Scalar.Variable

private def parameter (ts : Tokens) : Option (Param × Tokens) := do
  let (arg,ts) ← Objects.Public.Parser.parameter [] ts
  let some v := arg.result? | return (.inl arg,ts)
  guard (v.ty == .u64)
  return (.inr v,ts)

private def splitParams : List Param → Option (List Formal × List Scalar.Variable)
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
  let inputs := params.map fun p => p.elim id fun v => wordInput v.name
  let cells := params.zipIdx.filterMap fun (p,i) => p.elim (fun _ => none) fun v => some (i,v)
  return (⟨name,inputs,[],none⟩,cells,ts)

/-- Name an input region only when both extent operands identify that
    parameter. A result pointer uses its own pointee size. -/
def extent (s : Signature) : Tokens → Option (Region × Tokens)
  | .name ptr :: .symbol "," :: .name "sizeof" :: .symbol "*" :: .name id :: tail => do
    guard (ptr == id && s.result.isNone)
    let i ← s.outputs.findIdx? (·.name == ptr)
    return (.result i,tail)
  | ts => Objects.Public.Parser.extent s.inputs ts

end Parser
end Public
end Vive.C.Views
