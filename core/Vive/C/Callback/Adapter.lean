-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Trampoline

/-! Read the function containing the stack context, the foreign call, the post-call fault check and both publication branches. The callback, context pointer, input projections and final stage are resolved by name. -/
namespace Vive.C.Callback

namespace Parser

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

private def setup (tag : String) (self : Formal) : Read (String × String) := do
  let out ← stage
  expect ("struct " ++ tag)
  let ctx ← name
  expect ("= { .state = " ++ self.name ++ " };")
  return (out,ctx)

private def driver (cb ctx : String) : Read (String × String) := do
  expect "bool"
  let status ← name
  expect "="
  let symbol ← name
  expect ("(" ++ cb ++ ", &" ++ ctx ++ ",")
  return (status,symbol)

private def externalCall (cb ctx out : String) (sig : Signature) : Read (String × String × List Projection) := do
  let (status,symbol) ← driver cb ctx
  let args ← list (operand sig.params out)
  guard (args.getLast? == some none)
  let inputs ← liftM (args.dropLast.mapM id : Option (List Projection))
  expect ";"
  guard (sig.name :: cb :: out :: ctx :: status :: symbol :: names sig).Nodup
  return (status,symbol,inputs)

private def copies (status result out : String) : Read Publish := do
  let write := assignment result out
  expect ("if (" ++ status ++ ") {")
  let yes ← accept write
  expect "} else {"
  let no ← accept write
  expect ("} return " ++ status ++ "; }")
  return ⟨yes,no⟩

def adapter : Read Adapter := do
  let (callback,tag) ← trampoline
  let worker ← signature true
  let (out,ctx) ← setup tag worker.receiver
  let (status,symbol,inputs) ← externalCall callback.name ctx out worker
  let raiseFault ← accept ("if (" ++ ctx ++ ".fault) return -1;")
  guard (!raiseFault || callback.flag)
  let publish ← copies status worker.output out
  return {callback,worker,symbol,inputs,raiseFault,publish}

private def annotation := "/* Trusted ABI, exit occupancy and nounwind; no foreign semantics are proved. */"

def parse (text : String) : Option Adapter := do
  complete adapter (← Scalar.Lexer.tokenize (text.replace annotation " "))

end Parser

def resolve (unit : TranslationUnit) (name : String) : Option Adapter :=
  unit.definitions.findSome? fun text => (Parser.parse text).filter (·.worker.name == name)

end Vive.C.Callback
