-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Signature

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
open Callback.Parser (Read expect name)

structure Params where
  cb : String
  context : String
  data : String
  len : String
  out : String

private def callback : Read (String × String) := do
  expect "bool (*"
  let cb ← name
  expect ")(void *, const uint8_t *, size_t, uint64_t *), void *"
  return (cb,←name)

private def params : Read Params := do
  let (cb,context) ← callback
  expect ", const uint8_t *"
  let data ← name
  expect ", size_t"
  let len ← name
  expect ", uint64_t *"
  let out ← name
  expect ") {"
  return ⟨cb,context,data,len,out⟩

private def number : Read UInt64
  | .name "UINT64_MAX" :: ts => some (UInt64.ofNat (2^64-1),ts)
  | .number n :: ts => if n < 2^63 then some (UInt64.ofNat n,ts) else none
  | _ => none

private def declare (before : String) : Read (String × UInt64) := do
  expect before
  let key ← name
  expect "="
  return (key,←number)

private def testByte (p : Params) (pos : String) : Read UInt8 := do
  expect (p.data ++ "[" ++ pos ++ "] !=")
  let n ← number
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
  expect ("; " ++ pos ++ " < " ++ p.len ++ "; ++" ++ pos ++ ") {")
  return ⟨start,first,pos,initial⟩

private def skip (p : Params) (ix : Indices) : Read (UInt8 × UInt64) := do
  expect "if ("
  let delimiter ← testByte p ix.pos
  expect ("&& " ++ ix.pos ++ " +")
  let offset ← number
  expect ("!= " ++ p.len ++ ") continue;")
  return (delimiter,offset)

private def length (p : Params) (ix : Indices) : Read (String × UInt8) := do
  expect "size_t"
  let count ← name
  expect ("= " ++ ix.pos ++ " - " ++ ix.start ++ " + (")
  let delimiter ← testByte p ix.pos
  expect ");"
  return (count,delimiter)

private def attempt (p : Params) (ix : Indices) (count : String) : Read (String × UInt64) := do
  let (weight,init) ← declare "uint64_t"
  let args := [p.context,p.data ++ " + " ++ ix.start,count,"&" ++ weight]
  expect ("; if (!" ++ p.cb ++ "(" ++ String.intercalate ", " args ++ ")) { assert(" ++ weight ++ " ==")
  guard ((←number) == init)
  expect "); return false; }"
  return (weight,init)

private def step (p : Params) (ix : Indices) (symbol : String) : Read (UInt8 × UInt64 × UInt8 × UInt64 × UInt64) := do
  let (delim,offset) ← skip p ix
  let (count,sep) ← length p ix
  let (weight,marker) ← attempt p ix count
  guard [symbol,p.context,p.cb,p.data,p.len,p.out,ix.start,ix.pos,count,weight,"assert"].Nodup
  expect ("*" ++ p.out ++ " += " ++ weight ++ "; " ++ ix.start ++ " = " ++ ix.pos ++ " +")
  let adv ← number
  expect "; } return true; }"
  return (delim,offset,sep,marker,adv)

def body (symbol : String) : Read Loop := do
  expect ("bool " ++ symbol ++ "(")
  let p ← params
  expect ("*" ++ p.out ++ " =")
  let total ← number
  let ix ← indices p
  let (delim,last_,sep,mark,adv) ← step p ix symbol
  return ⟨total,ix.first,ix.initial,delim,last_,sep,mark,adv⟩

end Parser

/-- The supplied text is the active definition, or a C file with a
    top-level non-static definition beginning and ending on its own
    lines. Linking, preprocessing and LF=10 are ABI assumptions. -/
def definition (text symbol : String) : Option String := do
  let lines := (text.splitOn "\n").dropWhile (!·.startsWith ("bool " ++ symbol ++ "("))
  let fn := lines.takeWhile (· != "}")
  guard (fn.length < lines.length)
  return String.intercalate "\n" (fn ++ ["}"])

def parse (text symbol : String) : Option Loop := do
  let fn ← definition text symbol
  let tokens ← Scalar.Lexer.tokenize (fn.replace "'\\n'" " 10 ")
  Callback.Parser.complete (Parser.body symbol) tokens

structure Provider (text symbol : String) where
  sentinel : UInt64
  parsed : parse text symbol = some (canonical sentinel)

def capture (text symbol : String) : Option (Provider text symbol) :=
  match e : parse text symbol with
  | none => none
  | some loop => if h : loop = canonical loop.sentinel then some ⟨loop.sentinel,e.trans (congrArg some h)⟩ else none

end Vive.C.Callback.Lines
