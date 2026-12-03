-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header

/-! Execute the portable loop of a packed-word helper. Each iteration
    binds a 32-bit unsigned index, extracts the declared word locals,
    and updates the 64-bit accumulator. The source of the loop bound
    and of every evaluated expression is the supplied C body. -/
namespace Vive.C.Scalar.Packed
open Core.IR (LaneWidth LaneOp)
open Header (Bindings environment)

abbrev number (n : UInt64) : Number := ⟨.u64,n.toNat⟩

def inputs (a b acc : Number) (i : Nat) : Bindings := [("a",a),("b",b),("r",acc),("i",⟨.u32,i⟩)]

abbrev Bind := String × Expr

def declare (args : Bindings) (name : String) (value : Expr) : Option Bindings := do
  let v ← value.eval (environment args)
  return (name,converted .u64 v.val) :: args

def declarations (vars : List Bind) (args : Bindings) :=
  vars.foldlM (fun env v => declare env v.1 v.2) args

structure Loop where
  size : Nat
  locals : List Bind
  op : Binary
  rhs : Expr
  deriving DecidableEq, Repr

def Loop.step (p : Loop) (a b acc : Number) (i : Nat) : Option Number := do
  let vars ← declarations p.locals (inputs a b acc i)
  let v ← p.rhs.eval (environment vars)
  let r ← binary p.op acc v
  return converted .u64 r.val

def Loop.apply (p : Loop) (a b : UInt64) : Option Number := do
  guard (p.size < 2^32)
  (List.range p.size).foldlM (p.step (number a) (number b)) (number 0)

def profile (vector : Bool) : String → Option Bool
  | "#if defined(__clang__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__ && !defined(VV_LANES_PORTABLE)" => some vector
  | _ => none

/-- The indexed reader starts after the exact two-word formal list. -/
def lines (vector : Bool) (name text : String) : Option (List String) := do
  let source ← Header.preprocessing (profile vector) [] [] (text.splitOn "\n")
  let head :: rest := (source.splitOn "\n").map String.trim | none
  let [.name "static",.name "inline",.name "uint64_t",.name fn,.symbol "(",
    .name "uint64_t",.name "a",.symbol ",",.name "uint64_t",.name "b",.symbol ")",.symbol "{"] ←
    Lexer.tokenize head | none
  guard (fn == name)
  return match rest with | "(void)b;" :: tail => tail | _ => rest

def constants : Token → Tokens
  | .name "UINT8_MAX" => [.number 255]
  | .name "UINT32_MAX" => [.symbol "(",.name "uint32_t",.symbol ")",.number 4294967295]
  | t => [t]

def operand (ts : Tokens) : Option Expr := do
  let (v,[.symbol ";"]) ← Parser.expression {} (ts.flatMap constants) | none
  return v

private def body (count : Nat) (vars : List Bind) : List String → Option Loop
  | [line,"}","return r;","}"] => do
    let op ← if line.startsWith "r += " then some Binary.add else if line.startsWith "r |= " then some .bor else none
    let rhs ← operand (← Lexer.tokenize (line.drop 5))
    return ⟨count,vars.reverse,op,rhs⟩
  | line :: rest => do
    let .name "const" :: .name "uint64_t" :: .name var :: .symbol "=" :: ts ← Lexer.tokenize line | none
    let rhs ← operand ts
    body count ((var,rhs) :: vars) rest
  | [] => none

def readLoop (name text : String) : Option Loop := do
  let "uint64_t r = 0;" :: header :: rest ← lines false name text | none
  let [.name "for",.symbol "(",.name "unsigned",.name "i",.symbol "=", .number 0,.symbol ";",
    .name "i",.symbol "<",.number n,.symbol ";",.symbol "++",.name "i",.symbol ")",.symbol "{"] ←
    Lexer.tokenize header | none
  body n [] rest

end Vive.C.Scalar.Packed
