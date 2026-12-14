-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Source

/-! Read a supplied C line-processing provider. The grammar binds parameters and loop variables by their actual names. It records both delimiter tests, both initial indices, the end test and the successor offset independently. The assertion on a failed invocation tests the word’s initial sentinel. -/
namespace Vive.C.Callback.Lines

structure Loop where
  total : UInt64
  first : UInt64
  cursor : UInt64
  delimiter : UInt8
  lastOffset : UInt64
  separator : UInt8
  sentinel : UInt64
  advance : UInt64
  deriving DecidableEq, Repr

def canonical (sentinel : UInt64) : Loop := ⟨0,0,0,10,1,10,sentinel,1⟩

namespace Parser
open Read (skip after)
open Callback.Parser (name number)

structure Params where
  cb : String
  context : String
  data : String
  len : String
  out : String

private def callback : Read (String × String) := do
  let cb ← after "bool (*" name
  skip ")(void *, const uint8_t *, size_t, uint64_t *), void *"
  return (cb,←name)

private def params : Read Params := do
  let (cb,context) ← callback
  let data ← after ", const uint8_t *" name
  let len ← after ", size_t" name
  let out ← after ", uint64_t *" name
  skip ") {"
  return ⟨cb,context,data,len,out⟩

private def declare (before : String) : Read (String × UInt64) := do
  let key ← after before name
  skip "="
  return (key,←number)

private def testByte (p : Params) (pos : String) : Read UInt8 := do
  let n ← after (p.data ++ "[" ++ pos ++ "] !=") number
  guard (n.toNat < 256)
  return n.toUInt8

structure Indices where
  start : String
  first : UInt64
  pos : String
  initial : UInt64

private def indices (p : Params) : Read Indices := do
  let (start,first) ← declare "; for (size_t"
  let (pos,initial) ← declare ","
  skip ("; " ++ pos ++ " < " ++ p.len ++ "; ++" ++ pos ++ ") {")
  return ⟨start,first,pos,initial⟩

private def separator (p : Params) (ix : Indices) : Read (UInt8 × UInt64) := do
  skip "if ("
  let delimiter ← testByte p ix.pos
  let offset ← after ("&& " ++ ix.pos ++ " +") number
  skip ("!= " ++ p.len ++ ") continue;")
  return (delimiter,offset)

private def length (p : Params) (ix : Indices) : Read (String × UInt8) := do
  let count ← after "size_t" name
  skip ("= " ++ ix.pos ++ " - " ++ ix.start ++ " + (")
  let delimiter ← testByte p ix.pos
  skip ");"
  return (count,delimiter)

private def attempt (p : Params) (ix : Indices) (count : String) : Read (String × UInt64) := do
  let (weight,init) ← declare "uint64_t"
  let args := [p.context,p.data ++ " + " ++ ix.start,count,"&" ++ weight]
  skip ("; if (!" ++ p.cb ++ "(" ++ String.intercalate ", " args ++ ")) { assert(" ++ weight ++ " ==")
  guard ((←number) == init)
  skip "); return false; }"
  return (weight,init)

private def step (p : Params) (ix : Indices) (symbol : String) : Read (UInt8 × UInt64 × UInt8 × UInt64 × UInt64) := do
  let (delim,offset) ← separator p ix
  let (count,sep) ← length p ix
  let (weight,marker) ← attempt p ix count
  guard [symbol,p.context,p.cb,p.data,p.len,p.out,ix.start,ix.pos,count,weight,"assert"].Nodup
  let adv ← after ("*" ++ p.out ++ " += " ++ weight ++ "; " ++ ix.start ++ " = " ++ ix.pos ++ " +") number
  skip "; } return true; }"
  return (delim,offset,sep,marker,adv)

def body (symbol : String) : Read Loop := do
  let p ← after ("bool " ++ symbol ++ "(") params
  let total ← after ("*" ++ p.out ++ " =") number
  let ix ← indices p
  let (delim,last_,sep,mark,adv) ← step p ix symbol
  return ⟨total,ix.first,ix.initial,delim,last_,sep,mark,adv⟩

end Parser

def parse (text symbol : String) : Option Loop := do
  let fn ← hostDefinition text symbol
  let tokens ← Scalar.Lexer.tokenize (fn.replace "'\\n'" " 10 ")
  Read.complete (Parser.body symbol) tokens

structure Provider (text symbol : String) where
  sentinel : UInt64
  parsed : parse text symbol = some (canonical sentinel)

def capture (text symbol : String) : Option (Provider text symbol) :=
  match e : parse text symbol with
  | none => none
  | some loop => if h : loop = canonical loop.sentinel then some ⟨loop.sentinel,e.trans (congrArg some h)⟩ else none

end Vive.C.Callback.Lines
