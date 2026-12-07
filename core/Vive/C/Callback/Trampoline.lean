-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Signature

/-! Resolve the operand names at a trampoline’s worker call, retaining the raw argument positions and the packing of view descriptors. Parse the fault checks and the publication guard in their order of execution. -/
namespace Vive.C.Callback

namespace Parser
open Scalar (Tokens)

def names (p : Signature) := p.receiver.name :: p.output :: p.params.map Formal.name

structure Packing where
  local_ : String
  capture : Capture

private def packing (raw : List Formal) : Read Packing
  | .name ty :: .name id :: .symbol "=" :: .symbol "{" :: .name a :: .symbol "," ::
      .name b :: .symbol "}" :: .symbol ";" :: rest => do
    guard (Scalar.Lexer.identifier ty && Scalar.Lexer.identifier id)
    let data ← raw.findIdx? (·.name == a)
    let count ← raw.findIdx? (·.name == b)
    return (⟨id,.descriptor ty data count⟩,rest)
  | _ => none

private def series (item : Read α) : Nat → Read (List α)
  | 0 => pure []
  | n+1 => fun ts => match item.run ts with
    | none => some ([],ts)
    | some (head,ts) => do
      let (packed,rest) ← (series item n).run ts
      return (head::packed,rest)

private def actual : Read (String × Bool) := do
  let pointer ← accept "&"
  return (← name,pointer)

private def use (raw : List Formal) (packed : List Packing) (a : String × Bool) : Option Use := do
  if let some d := packed.find? (·.local_ == a.1) then return ⟨d.capture,a.2⟩
  return ⟨.argument (← raw.findIdx? (·.name == a.1)),a.2⟩

def stage : Read String := do
  expect "uint64_t"
  let id ← name
  expect ";"
  return id

def assignment (target src : String) := "*" ++ target ++ " = " ++ src ++ ";"

private def publication (status output stage_ : String) : Read Publish := do
  let write := assignment output stage_
  if ← accept ("if (" ++ status ++ ") " ++ write) then return ⟨true,false⟩
  if ← accept ("if (!" ++ status ++ ") " ++ write) then return ⟨false,true⟩
  let copy ← accept write
  return ⟨copy,copy⟩

private def contextField : Read Formal := do
  let field ← formal false
  guard (field.name != "fault")
  expect ";"
  return field

private def contextDecl : Read (String × List Formal × Bool) := do
  expect "struct"
  let tag ← name
  expect "{"
  let fields ← series contextField (←get).length
  guard (!fields.isEmpty && (fields.map Formal.name).Nodup)
  let flag ← accept "bool fault;"
  expect "};"
  return (tag,fields,flag)

private def entry (tag : String) (cb : Signature) : Read (String × Bool) := do
  expect ("struct " ++ tag ++ " *")
  let ctx ← name
  expect ("= (struct " ++ tag ++ " *)" ++ cb.receiver.name ++ ";")
  let guardFault ← accept ("if (" ++ ctx ++ "->fault) return false;")
  return (ctx,guardFault)

private def call (ctx : String) (fields : List Formal) : Read (String × String × List (String × Bool)) := do
  expect "int"
  let status ← name
  expect "="
  let target ← name
  expect "("
  for field in fields do expect (ctx ++ "->" ++ field.name ++ ",")
  let args ← list actual
  expect ";"
  return (status,target,args)

private def invocation (cb : Signature) (ctx : String) (fields : List Formal) : Read (String × String × String × List Use) := do
  let packs ← series (packing cb.params) (←get).length
  let out ← stage
  let (status,target,args) ← call ctx fields
  guard (args.getLast? == some (out,true))
  let inputs ← liftM (args.dropLast.mapM (use cb.params packs))
  guard (cb.name :: ctx :: out :: status :: target :: names cb ++ packs.map Packing.local_).Nodup
  guard (packs.all fun d => inputs.any (·.source == d.capture))
  return (out,status,target,inputs)

def trampoline : Read (Trampoline × String) := do
  let (tag,fields,flag) ← contextDecl
  let cb ← signature false
  let (ctx,guardFault) ← entry tag cb
  let (out,status,target,inputs) ← invocation cb ctx fields
  let catchFault ← accept ("if (" ++ status ++ " < 0) { " ++ ctx ++ "->fault = true; return false; }")
  guard (flag || (!guardFault && !catchFault))
  let publish ← publication status cb.output out
  expect ("return " ++ status ++ "; }")
  return (⟨cb.name,fields,flag,guardFault,cb.params.map Formal.ty,target,inputs,catchFault,publish⟩,tag)

end Parser

end Vive.C.Callback
