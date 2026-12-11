-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Syntax
import Vive.C.Scalar.Header.Tokens
import Vive.C.Scalar.Function

/-! Read the actual worker and host signatures. A host declaration has one function pointer followed by its private context. Both sides stage their final result through a word pointer. -/
namespace Vive.C.Callback

open Scalar (Tokens)
namespace Parser

abbrev Read := Scalar.TokenReader

def expect (frag : String) : Read Unit := fun ts => do
  return ((),← Scalar.Header.consume frag ts)

def accept (frag : String) : Read Bool := fun ts =>
  match Scalar.Header.consume frag ts with
  | some rest => some (true,rest)
  | none => some (false,ts)

def word : Read String
  | .name id :: ts => some (id,ts)
  | _ => none

def name : Read String := do
  let id ← word
  guard (Scalar.Lexer.identifier id && id != "size_t" && id != "UINT64_MAX")
  return id

/-- The closing parenthesis is consumed. -/
def list (read : Read α) : Read (List α) := Scalar.TokenReader.parameters read

def complete (p : Read α) (ts : Tokens) : Option α := do
  let (v,[]) ← p.run ts | none
  return v

private def formalType (form : Scalar.Parser.PointerForm) : Read FormalType := do
  let immutable ← accept "const"
  let base ← word
  let pointer ← modifyGet (Scalar.Parser.pointer form)
  return {base,immutable,pointer}

def typeName := formalType .ordinary

def formal (restricted : Bool) : Read Formal := do
  let ty ← formalType (if restricted then .restricted else .ordinary)
  return ⟨ty,← name⟩

def ends (xs : List α) : Option (α × List α × α) := do
  let first::rest := xs | none
  return (first,rest.dropLast,← rest.getLast?)

def signature (internal : Bool) : Read Signature := do
  expect (if internal then "static inline" else "static")
  let faulty ← accept "int"
  guard (!faulty || internal)
  if !faulty then expect "bool"
  let sym ← name
  expect "("
  let args ← list (formal internal)
  let (self,inputs,result) ← liftM (ends args)
  guard (result.ty == stageType && (internal || self.ty == contextType))
  guard (sym :: args.map Formal.name).Nodup
  expect "{"
  return ⟨sym,faulty,self,inputs,result.name⟩

def worker (text : String) : Option Signature := do
  let cleaned ← Scalar.Lexer.functionSource text
  let header ← (cleaned.splitOn "{").head?
  let ts ← Scalar.Lexer.tokenize (header ++ "{")
  guard (cleaned.contains '{')
  complete (signature true) ts

private def rawList : Read (List FormalType) := do
  let (self,args,result) ← liftM (ends (← list typeName))
  guard (self == contextType && result == stageType)
  return args

def prototype (symbol : String) : Read Prototype := do
  expect ("extern bool " ++ symbol ++ "(bool (*)(")
  let callback ← rawList
  expect ","
  let inputs ← rawList
  expect ";"
  return {callback,inputs}

end Parser

def declaration (texts : List String) (symbol : String) : Option Prototype :=
  texts.findSome? fun text => (text.splitOn "\n").findSome? fun line => do
    guard (line.startsWith "extern bool ")
    Parser.complete (Parser.prototype symbol) (← Scalar.Lexer.tokenize line)

def worker (defs : List String) (name : String) : Option Signature :=
  defs.findSome? fun s => (Parser.worker s).filter (·.name == name)

end Vive.C.Callback
