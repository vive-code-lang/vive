-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header

/-! Read the selected unsigned product helper from a supplied C header.
Both implementations use immutable arithmetic locals followed by an
aggregate initializer in the declared high, low field order. -/
namespace Vive.C.Scalar.Header.Product

abbrev Var := String × CType × Expr

structure Function where
  locals : List Var
  high : Expr
  low : Expr
  deriving DecidableEq, Repr

def declare (values : Bindings) (var : Var) : Option Bindings := do
  let (name,ty,expr) := var
  return (name,converted ty (← expr.eval (environment values)).val) :: values

def inputs (a b : UInt64) : Bindings := [("a",⟨.u64,a.toNat⟩),("b",⟨.u64,b.toNat⟩)]

def output (values : Bindings) (hi lo : Expr) : Option (Number × Number) := do
  let high ← hi.eval (environment values)
  let low ← lo.eval (environment values)
  return (converted .u64 high.val,converted .u64 low.val)

def Function.apply (fn : Function) (a b : UInt64) : Option (Number × Number) := do
  let values ← fn.locals.foldlM declare (inputs a b)
  output values fn.high fn.low

private def body : Nat → Option CType → Tokens → Option Function
  | 0,_,_ => none
  | _+1,none,.name "const" :: .name "vv_product_words" :: .name dst :: .symbol "=" :: .symbol "{" :: ts => do
    let (hi,.symbol "," :: rest) ← Parser.expression {} ts | none
    let (lo,[.symbol "}",.symbol ";",.name "return",.name ret,.symbol ";",.symbol "}"]) ← Parser.expression {} rest | none
    guard (ret == dst && Lexer.identifier dst)
    return ⟨[],hi,lo⟩
  | k+1,ty,ts => do
    let (declared,rest) ← match ty,ts with
      | some t,ts => pure (t,ts)
      | none,.name "const" :: .name t :: ts => do pure (← CType.parse? t,ts)
      | _,_ => none
    let .name id :: .symbol "=" :: after := rest | none
    guard (Lexer.identifier id)
    let (expr,.symbol punctuation :: remaining) ← Parser.expression {} after | none
    let same ← match punctuation with
      | "," => pure (some declared)
      | ";" => pure none
      | _ => none
    let more ← body k same remaining
    return {more with locals := (id,declared,expr) :: more.locals}

private def getType (text : String) : Bool :=
  (text.splitOn "\n").any fun line =>
    line.trim.endsWith "vv_product_words;" &&
      (Lexer.tokenize line == some [.name "typedef",.name "struct",.symbol "{",.name "uint64_t",.name "hi",
        .symbol ",",.name "lo",.symbol ";",.symbol "}",.name "vv_product_words",.symbol ";"])

def read (wide : Bool) (text : String) : Option Function := do
  guard (getType text)
  let switch := fun line => if line == "#if defined(__SIZEOF_INT128__)" then some wide else none
  let source ← Header.source switch text "vv_word_product" "vv_product_words"
  let .name "static" :: .name "inline" :: .name "vv_product_words" :: .name "vv_word_product" ::
      .symbol "(" :: .name "uint64_t" :: .name "a" :: .symbol "," :: .name "uint64_t" :: .name "b" ::
      .symbol ")" :: .symbol "{" :: rest ← Lexer.tokenize source | none
  body rest.length none rest

def load (x : String) := Expr.load (.outer (.name x))

def native : Function :=
  ⟨[("full",.uwide,.binary .mul (.cast .uwide (load "a")) (load "b"))],
    WordProduct.high (load "full"),WordProduct.low (load "full")⟩

def lo (x : String) := Expr.cast .u32 (load x)
def hi (x : String) := Expr.binary .shr (load x) (.literal .int 32)
def mul (x y : String) := Expr.binary .mul (load x) (load y)
def carry := Expr.binary .add (.binary .add (hi "ll") (lo "hl")) (lo "lh")
def high := Expr.binary .add (.binary .add (.binary .add (mul "ah" "bh") (hi "hl")) (hi "lh")) (hi "carry")
def low := Expr.binary .bor (.binary .shl (load "carry") (.literal .int 32)) (lo "ll")

def portable : Function :=
  ⟨[("al",.u64,lo "a"),("bl",.u64,lo "b"),("ah",.u64,hi "a"),("bh",.u64,hi "b"),
    ("ll",.u64,mul "al" "bl"),("hl",.u64,mul "ah" "bl"),("lh",.u64,mul "al" "bh"),("carry",.u64,carry)],
    high,low⟩

structure Accepted (wide : Bool) (header : String) where
  fn : Function
  parsed : read wide header = some fn
  valid : fn = native ∨ fn = portable

def inspect (wide : Bool) (header : String) : Option (Accepted wide header) :=
  match parsed : read wide header with
  | some fn => if h : fn = native ∨ fn = portable then some ⟨fn,parsed,h⟩ else none
  | none => none

end Vive.C.Scalar.Header.Product
