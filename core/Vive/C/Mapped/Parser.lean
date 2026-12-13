-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Parser.Signature
import Vive.C.Mapped.Parser.Extent
import Vive.C.Scalar.Tuple.Parser

/-!
# The complete C wrapper for mapped records

Read the declared parameters, count checks and range tests before
descriptor construction. Bind every actual to its input or fresh
result local. Check the refusal and all published stores or fields.
-/
namespace Vive.C.Mapped
open Scalar (Tokens Variable)

structure Wrapper where
  head : Parser.Signature
  checks : Guards
  call : Scalar.Parser.Tuple.Call
  /-- Each refusal field is zero or comes from the given worker slot. -/
  errors : Option (List (Option Nat)) := none

def Wrapper.byValue (w : Wrapper) := w.head.result.isSome

def Wrapper.footprints (w : Wrapper) := w.head.footprints

def Wrapper.arguments (w : Wrapper) (h : Heap) :=
  w.head.inputs.zipWith (fun arg v => (arg.value h,v.pointer)) w.call.actuals

namespace Parser

private def descriptors : List Input → Tokens → Option (List String × List String × Tokens)
  | [],ts => some ([],[],ts)
  | x::xs,ts => do
    match x.kind.descriptor with
    | none =>
      let (params,vars,rest) ← descriptors xs ts
      return (x.name::params,vars,rest)
    | some expected =>
      let .name tag :: .name id :: .symbol "=" :: .symbol "{" :: .name p :: .symbol "," ::
        .name n :: .symbol "}" :: .symbol ";" :: ts := ts | none
      guard (tag == expected && p == x.name && n == x.length && Scalar.Lexer.identifier id)
      let (params,vars,rest) ← descriptors xs ts
      return (id::params,id::vars,rest)

private def distinct (head : Signature) (locals cached : List String) (call : Scalar.Parser.Tuple.Call) :=
  let reserved := Views.Guards.helpers ++ ["vv_addr_range","vv_slice","vv_bytes","vv_mutbytes","size_t","uintmax_t","SIZE_MAX"]
  let args := head.inputs.flatMap Input.names
  let ptr := if head.result.isSome then [] else head.outputs.map Variable.name
  allDistinct (head.name :: call.target :: args ++ ptr ++ locals ++ cached ++ call.staged.map Variable.name ++ reserved)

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

private def failure (head : Signature) (locals : List Variable) (ts : Tokens) :
    Option (Option (List (Option Nat)) × Tokens) := do
  let some ty := head.result.filter (·.refused) | return (none,← Scalar.Parser.Tuple.decline head.result ts)
  let .name "return" :: .symbol "(" :: .name "struct" :: .name tag :: .symbol ")" ::
      .symbol "{" :: .symbol "." :: .name "refused" :: .symbol "=" :: .name "true" :: rest := ts | none
  guard (tag == ty.tag)
  let (fields,tail) ← errorFields (ty.fields.zip locals) head.inputs.length rest
  return (some fields,tail)

def parse (kinds : List Kind) (text : String) : Option Wrapper := do
  let (head,ts) ← signature kinds text
  let decline := Scalar.Parser.Tuple.decline head.result
  let (cached,checks,ts) ← guards head.footprints decline ts
  let (args,vars,ts) ← descriptors head.inputs ts
  let (call,ts) ← Scalar.Parser.Tuple.caller ts
  guard (call.staged.length == head.outputs.length && call.staged.all (·.ty == .u64))
  guard (distinct head vars cached call && call.supplied args)
  let (errors,ts) ← failure head call.staged ts
  guard (Scalar.Parser.Tuple.publication head.result head.outputs call.staged ts)
  return ⟨head,checks,call,errors⟩

end Parser
end Vive.C.Mapped
