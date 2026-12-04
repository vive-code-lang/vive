-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Arrays.Execution
import Vive.C.Scalar.Header.Tokens

namespace Vive.C.Objects.Arrays
namespace Helper
open Scalar (Expr Lookup)
open Machine (Datum Loan)
open Scalar.Header (functionTokens consume complete)

structure Body where
  refused : Expr
  nonempty : Expr
  offset : Expr
  count : Expr
  deriving DecidableEq, Repr

def signature := "vv_slice *out, const void *data, size_t len, uint64_t start, uint64_t count, size_t stride"

/-- Parse the complete helper, including the typed cast before the
    offset calculation and the null arm for a zero count. -/
def parse (header : String) : Option Body := do
  let ts ← functionTokens header "vv_slice_open" signature
  let ts ← consume "if (" ts
  let (fail,ts) ← Scalar.Parser.expression {} ts
  let ts ← consume ") return false; out->data =" ts
  let (condition,ts) ← Scalar.Parser.head (2*ts.length+1) {} ts
  let ts ← consume "? (const unsigned char *)data + (size_t)" ts
  let (offset,ts) ← Scalar.Parser.expression {} ts
  let ts ← consume ": NULL; out->len = (size_t)" ts
  let (n,ts) ← Scalar.Parser.expression {} ts
  complete "; return true; }" ts
  return ⟨fail,condition,offset,n⟩

def var (k : String) := Expr.load (.outer (.name k))

def expected : Body :=
  let len := var "len"
  let start := var "start"
  let count := var "count"
  ⟨.orElse (.binary .gt start len) (.binary .gt count (.binary .sub len start)),
    count,.binary .mul start (var "stride"),count⟩

def declaration := ["typedef struct vv_slice {","const void *data;","size_t len;","} vv_slice;"]
abbrev declared (header : String) :=
  let lines := (header.splitOn "\n").map String.trim
  ∃ i ∈ List.range lines.length, (lines.drop i).take declaration.length = declaration

def checked (header : String) := decide (declared header) && parse header == some expected

def word (n : UInt64) : Scalar.Cell := ⟨.u64,some n.toNat,true⟩
def env (len start count stride : UInt64) : Lookup
  | .outer (.name "len") => some (word len)
  | .outer (.name "start") => some (word start)
  | .outer (.name "count") => some (word count)
  | .outer (.name "stride") => some (word stride)
  | _ => none

def Body.apply (body : Body) (size i n : UInt64) (width : Nat)
    (child : UInt64 → UInt64 → Datum) : Option (Option Datum) := do
  let get := env size i n width.toUInt64
  if ← Views.test get body.refused then return none
  if ← Views.test get body.nonempty then
    let pos ← Views.value get body.offset
    let length ← Views.value get body.count
    return some (child pos length)
  else
    guard ((← Views.value get body.count) == 0)
    return some .emptySlice

def Body.run (body : Body) (src : Loan) (i n : UInt64) (width : Nat) :=
  body.apply src.length.toUInt64 i n width fun pos count =>
    .loan {src with off := src.off + pos.toNat, length := count.toNat}

def invokeDescriptor (header : String) (v : View) (i n : UInt64) (width : Nat) :=
  (parse header).bind fun body => body.apply v.length i n width fun pos count =>
    .descriptor ⟨v.region,v.start+pos,count⟩

def invoke (header : String) (p : Loan) (i n : UInt64) (width : Nat) :=
  (parse header).bind fun body => body.run p i n width
end Helper

end Vive.C.Objects.Arrays
