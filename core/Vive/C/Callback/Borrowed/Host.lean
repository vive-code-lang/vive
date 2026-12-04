-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Borrowed.Forward
import Vive.C.Callback.Source

/-! Read the supplied call_weigh definition. Its designated initializers are resolved against the member aliases in the actual C object declaration. Its local array lends the requested prefix, and the host forwards the callback’s status and staged result directly. -/
namespace Vive.C.Callback.Borrowed

open Core.Reference.Library.BorrowedCallback (Weights)
namespace Host

structure Sample where
  key : UInt64
  grade : Int16
  weights : Array UInt64
  count : UInt64
  deriving Repr, DecidableEq

structure Parameters where
  visit : String
  receiver : String
  out : String

structure Fields where
  record : String
  key : String
  grade : String

def fields (u : TranslationUnit) (name : String) : Option Fields := do
  let d ← Objects.Declarations.lookup (Objects.Declarations.registry u.declarations) name
  let .record _ [key,grade] := d.form | none
  guard (key.type_ == "uint64_t" && grade.type_ == "int16_t" && key.alias != grade.alias)
  return ⟨name,key.alias,grade.alias⟩

namespace Parser
open Callback.Parser (Read expect name accept number)
private def signature (sym row : String) : Read Parameters := do
  expect ("bool " ++ sym ++ "(bool (*")
  let visit ← name
  expect (")(void *, const " ++ row ++ " *, const uint64_t *, size_t, uint64_t *), void *")
  let receiver ← name
  expect ", uint64_t *"
  let out ← name
  expect ") {"
  return {visit,receiver,out}

private def signed : Read Int16 := do
  let neg ← accept "-"
  let (.number n :: tail) ← get | failure
  guard (if neg then n ≤ 32768 else n < 32768)
  set tail
  let x := Int.ofNat n
  return (if neg then -x else x).toInt16

private def object (f : Fields) : Read (String × UInt64 × Int16) := do
  expect f.record
  let id ← name
  expect ("= { ." ++ f.key ++ " =")
  let key ← number
  expect (", ." ++ f.grade ++ " =")
  let grade ← signed
  expect "};"
  return (id,key,grade)

private def words : Nat → Read (List UInt64)
  | 0 => failure
  | n+1 => do
    let x ← number
    if ← accept "," then return x :: (←words n)
    expect "};"
    return [x]

private def array : Read (String × Array UInt64) := do
  expect "uint64_t"
  let key ← name
  expect "[] = {"
  return (key,(←words (←get).length).toArray)

private def tail (sig : Parameters) (row arr : String) : Read UInt64 := do
  expect ("return " ++ sig.visit ++ "(" ++ sig.receiver ++ ",&" ++ row ++ "," ++ arr ++ ",")
  let count ← number
  expect ("," ++ sig.out ++ "); }")
  return count

def body (sym : String) (f : Fields) : Read Sample := do
  let args ← signature sym f.record
  let (r,key,grade) ← object f
  let (id,xs) ← array
  let count ← tail args r id
  guard [sym,args.visit,args.receiver,args.out,r,id,f.record].Nodup
  return ⟨key,grade,xs,count⟩

end Parser

def read (text : String) (u : TranslationUnit) (sym record : String) : Option Sample := do
  let fields_ ← fields u record
  let ts ← Scalar.Lexer.tokenize (← hostDefinition text sym)
  Callback.Parser.complete (Parser.body sym fields_) ts

def Sample.row (x : Sample) := Pointer.row x.key (.word x.grade.toUInt16.toUInt64)
def Sample.raw (x : Sample) : List (Raw Pointer) := [.value x.row,.value (.words x.weights 0),.extent x.count.toNat]
def Sample.packet (x : Sample) : Weights := ⟨x.key,.word x.grade.toUInt16.toUInt64,x.weights.toSubarray 0 x.count.toNat⟩

def supply (text : String) (u : TranslationUnit) (record : String) : Callback.Host Pointer := fun sym args => do
  guard args.isEmpty
  let host ← read text u sym record
  return .call host.raw none .done

structure Implementation (text : String) (u : TranslationUnit) (sym record : String) where
  sample : Sample
  found : read text u sym record = some sample
  valid : sample.count.toNat ≤ sample.weights.size

def inspect (text : String) (u : TranslationUnit) (sym record : String) : Option (Implementation text u sym record) :=
  match h : read text u sym record with
  | some s => if ok : s.count.toNat ≤ s.weights.size then some ⟨s,h,ok⟩ else none
  | _ => none

end Host

end Vive.C.Callback.Borrowed
