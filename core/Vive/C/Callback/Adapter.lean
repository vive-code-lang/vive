-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Trampoline
import Vive.C.Scalar.Foreign.Handler
import Vive.C.TranslationUnit

/-! Read the function containing the stack context, the foreign call, the post-call fault check and both publication branches. The callback, context pointer, input projections and final stage are resolved by name. -/
namespace Vive.C.Callback

namespace Parser
open Read (skip after accept complete)
open Scalar.TokenReader (parameters)

private def operand (params : List Formal) (out : String) : Read (Option Projection) := do
  if ← accept ("&" ++ out) then return none
  let deref ← accept "*"
  let id ← name
  let i ← liftM (params.findIdx? (·.name == id))
  let formal ← liftM params[i]?
  let dot := if formal.ty.pointer then "->" else "."
  if !deref && (←accept (dot ++ "data")) then return some (.data i)
  if !deref && (←accept (dot ++ "len")) then return some (.count i)
  guard (deref == formal.ty.pointer)
  return some (.value i)

private def setup (tag : String) (fields params : List Formal) : Read (String × String) := do
  let out ← stage
  let ctx ← after ("struct " ++ tag) name
  guard (fields.length ≤ params.length)
  skip "= {"
  for ((field,param),i) in (fields.zip params).zipIdx do
    if i > 0 then skip ","
    skip ("." ++ field.name ++ " = " ++ param.name)
  skip "};"
  return (out,ctx)

private def driver (cb ctx : String) : Read (String × String) := do
  let status ← after "bool" name
  let symbol ← after "=" name
  skip ("(" ++ cb ++ ", &" ++ ctx ++ ",")
  return (status,symbol)

private def externalCall (cb ctx out : String) (sig : Signature) (sent : List Formal) : Read (String × String × List Projection) := do
  let (status,symbol) ← driver cb ctx
  let args ← parameters (operand sent out)
  guard (args.getLast? == some none)
  let inputs ← liftM (args.dropLast.mapM id : Option (List Projection))
  skip ";"
  guard (sig.name :: cb :: out :: ctx :: status :: symbol :: names sig).Nodup
  return (status,symbol,inputs)

private def copies (status result out : String) : Read Publish := fun ts => do
  let (yes,no) ← Scalar.Foreign.Parser.exitBodies status ts
  let write := complete (accept (assignment result out))
  return (⟨← write yes, ← write no⟩,[])

def adapter : Read Adapter := do
  let (callback,tag) ← trampoline
  let worker ← signature true
  let args := worker.receiver :: worker.params
  let (out,ctx) ← setup tag callback.context args
  let (status,symbol,inputs) ← externalCall callback.name ctx out worker (args.drop callback.context.length)
  let raiseFault ← accept ("if (" ++ ctx ++ ".fault) return -1;")
  guard (!raiseFault || callback.flag)
  let publish ← copies status worker.output out
  return {callback,worker,symbol,inputs,raiseFault,publish}

def parse (text : String) : Option Adapter := do
  complete adapter (← Scalar.Lexer.tokenize (Scalar.Foreign.Parser.unannotated text))

end Parser

def resolve (unit : TranslationUnit) (name : String) : Option Adapter :=
  unit.definitions.findSome? fun text => (Parser.parse text).filter (·.worker.name == name)

end Vive.C.Callback
