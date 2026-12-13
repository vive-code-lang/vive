-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Inputs
import Vive.C.Scalar.Adapter.Signature

/-! Read the actual public parameter types, including application
typedefs and C struct pointers. Each counted parameter supplies its
own size_t argument immediately following the pointer. -/
namespace Vive.C.Mapped.Parser
open Scalar (Tokens Variable)
open Scalar.Parser.Tuple (ResultType functionWith)

private structure Parameter where
  ctype : String
  name : String

private def words : Tokens → List String × Tokens
  | .name token :: rest =>
    let (ts,last) := words rest
    (token::ts,last)
  | xs => ([],xs)

private def parameter (ts : Tokens) : Option (Parameter × Tokens) := do
  let (names,tail) := words ts
  let (ts,id,more) ← match tail with
    | .symbol "*" :: .name id :: rest => some (names ++ ["*"],id,rest)
    | _ => names.getLast?.map fun n => (names.dropLast,n,tail)
  guard (Scalar.Lexer.identifier id)
  return (⟨String.intercalate " " ts,id⟩,more)

private def takeInputs : List Kind → List Parameter → Option (List Input × List Parameter)
  | [],args => some ([],args)
  | k::rest,arg::more => do
    guard (arg.ctype == k.ctype)
    let (count,tail) ← match k.descriptor,more with
      | none,_ => some ("",more)
      | some _,⟨"size_t",len⟩ :: ps => some (len,ps)
      | _,_ => none
    let (later,ps) ← takeInputs rest tail
    return (⟨k,arg.name,count⟩::later,ps)
  | _,_ => none

structure Signature where
  name : String
  inputs : List Input
  outputs : List Variable
  result : Option ResultType

def Signature.footprints (s : Signature) :=
  Mapped.footprints s.inputs (if s.result.isSome then [] else s.outputs.map Variable.name)

def signature (kinds : List Kind) (text : String) : Option (Signature × Tokens) := do
  let (result,name,params,ts) ← functionWith parameter text (marked := true)
  let (ins,rest) ← takeInputs kinds params
  let out ← match result with
    | none => rest.mapM fun a => do
      guard (a.ctype == "uint64_t *")
      return Variable.mk .u64 a.name true
    | some d => do
      guard (rest.isEmpty && d.fields.all (·.ty == .u64))
      pure d.fields
  return (⟨name,ins,out,result⟩,ts)

end Vive.C.Mapped.Parser
