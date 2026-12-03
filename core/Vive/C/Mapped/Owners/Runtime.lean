-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Owners.Runtime.Parser

/-! The accepted owner helper stages. The allocation plan checks
the representable byte size and the returned pointer before its
descriptor write. Both macros receive the requested word count. -/
namespace Vive.C.Mapped.Owners.Runtime

open Scalar (Expr)
namespace Expected

def var (name : String) := Expr.load (.outer (.name name))
def words := var "words"
def overwritten := var "overwritten"
def data := var "data"
def n := Expr.cast .u64 words
def width := Expr.literal .u64 8
def maxSize := Expr.literal .u64 (2^64-1)
def tooLarge := Expr.binary .gt words (.binary .div maxSize width)
def request (f : Flavor) : Request := ⟨f,n,width⟩
def failed := Expr.andAlso words (.unary .logicalNot data)
def index := Expr.cast .u64 (var "offset")
def acquire : Acquire := ⟨tooLarge,words,overwritten,request .overwrite,request .zeroed,failed,n⟩
def release := [Action.receipt,.free,.clearPointer,.clearLength]
def library (observe : Bool) : Library := ⟨index,acquire,false,true,observe,release⟩

end Expected

structure Checked (observe : Bool) (header : String) where
  library : Library
  read : Parser.library observe header = some library
  same : library = Expected.library observe

def inspect? (observe : Bool) (header : String) : Option (Checked observe header) :=
  match h : Parser.library observe header with
  | none => none
  | some l => if eq : l = Expected.library observe then some ⟨l,h,eq⟩ else none

end Vive.C.Mapped.Owners.Runtime
